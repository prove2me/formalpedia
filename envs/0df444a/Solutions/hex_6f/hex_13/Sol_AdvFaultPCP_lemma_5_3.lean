-- Prove2me | solution 1 for AdvFaultPCP.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:26:11.904418+00:00
-- url     : https://prove2.me/submissions/f122bec7-2b5c-4fc5-80e1-42777c1cf69d

import Mathlib
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_13.hex_45.Def_AdvFaultPCP_AlphabetSim

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open AdvFaultPCP

namespace AdvFaultPCP.L53

open Circuit

lemma mask_univ {N F : Type} [Fintype N] [Zero F] (s : N → F) : mask Finset.univ s = s := by
  funext j; simp [mask]

lemma runF_zero_univ {F N : Type} [Fintype N] [Zero F] (R : Circuit F N)
    (hact : ∀ t, R.act t = Finset.univ) (y : N → F) : runF R noFault y 0 = y := by
  simp [runF, hact, mask_univ]

lemma runF_succ_univ {F N : Type} [Fintype N] [Zero F] (R : Circuit F N)
    (hact : ∀ t, R.act t = Finset.univ) (y : N → F) (t : ℕ) :
    runF R noFault y (t + 1) = R.layer t (runF R noFault y t) := by
  simp [runF, hact, mask_univ, noFault]

lemma push_id {F N : Type} [Zero F] (x : N → F) : push (fun p : N => p) x = x := by
  funext j
  simp only [push]
  have h : ∃ i, (fun p : N => p) i = j := ⟨j, rfl⟩
  rw [dif_pos h]
  congr 1
  exact h.choose_spec

lemma push_apply {ι N F : Type} [Zero F] (e : ι → N) (he : Function.Injective e) (x : ι → F)
    (i : ι) : push e x (e i) = x i := by
  simp only [push]
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  rw [dif_pos h]
  congr 1
  exact he h.choose_spec

lemma inj_range_of_inv {α β : Type} (f : α → β) (g : β → α) (h1 : ∀ x, g (f x) = x)
    (h2 : ∀ y, f (g y) = y) : Function.Injective f ∧ Set.range f = Set.univ :=
  ⟨Function.LeftInverse.injective h1, Set.range_eq_univ.mpr (Function.RightInverse.surjective h2)⟩

variable {Fr Fq : Type} [Field Fr] [Field Fq] [Algebra Fr Fq] {κ : ℕ}

/-- The matrix of multiplication by `a` in the `ϕ`-coordinates. -/
noncomputable def mulMat (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (c c' : Fin κ) : Fr :=
  ϕ.symm (a * ϕ (Pi.single c' 1)) c

lemma vec_expand (x : Fin κ → Fr) : x = ∑ c', x c' • (Pi.single c' (1 : Fr) : Fin κ → Fr) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma mul_coord (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (x : Fin κ → Fr) (c : Fin κ) :
    ϕ.symm (a * ϕ x) c = ∑ c', mulMat ϕ a c c' * x c' := by
  conv_lhs => rw [vec_expand x]
  rw [map_sum, Finset.mul_sum]
  simp only [map_smul, mul_smul_comm, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [mulMat, mul_comm]

variable [NeZero κ]

/-- The shift `t mod κ`. -/
def sh (t : ℕ) : Fin κ := ⟨t % κ, Nat.mod_lt _ (NeZero.pos κ)⟩

lemma sum_sh {M : Type} [AddCommMonoid M] (f : Fin κ → M) (c : Fin κ) :
    ∑ i ∈ Finset.range κ, f (c + sh i) = ∑ c', f c' := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (c + sh i))]
  have h : ∀ σ : Fin κ, sh (κ := κ) (σ : ℕ) = σ := by
    intro σ
    ext
    simp [sh, Nat.mod_eq_of_lt σ.isLt]
  simp only [h]
  exact Equiv.sum_comp (Equiv.addLeft c) f

/-! ### `CX^a` -/

/-- The `r`-ary circuit for `CX^a`: in layer `t < κ` the `κ` gates `CX^{M_{c, c+t}}` act on
`(x_{c+t}, y_c)`; later layers are `CX^0`. -/
noncomputable def cxCirc (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) : Circuit Fr (Fin 2 × Fin κ) where
  T := κ ^ 3
  act _ := Finset.univ
  layer t s p := if p.1 = 0 then s p else
    (if t < κ then mulMat ϕ a p.2 (p.2 + sh t) else 0) * s (0, p.2 + sh t) + s p

lemma cx_layer0 (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (t : ℕ) (s : Fin 2 × Fin κ → Fr)
    (c : Fin κ) : (cxCirc ϕ a).layer t s (0, c) = s (0, c) := by
  simp [cxCirc]

lemma cx_layer1 (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (t : ℕ) (s : Fin 2 × Fin κ → Fr)
    (c : Fin κ) : (cxCirc ϕ a).layer t s (1, c) =
      (if t < κ then mulMat ϕ a c (c + sh t) else 0) * s (0, c + sh t) + s (1, c) := by
  simp [cxCirc]

lemma cx_run (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (y : Fin 2 × Fin κ → Fr) (t : ℕ) :
    ∀ c : Fin κ, runF (cxCirc ϕ a) noFault y t (0, c) = y (0, c) ∧
      runF (cxCirc ϕ a) noFault y t (1, c) = y (1, c) +
        ∑ i ∈ Finset.range (min t κ), mulMat ϕ a c (c + sh i) * y (0, c + sh i) := by
  induction t with
  | zero =>
    intro c
    rw [runF_zero_univ _ (fun _ => rfl)]
    simp
  | succ t ih =>
    intro c
    rw [runF_succ_univ _ (fun _ => rfl)]
    constructor
    · rw [cx_layer0]
      exact (ih c).1
    · rw [cx_layer1, (ih c).2, (ih (c + sh t)).1]
      by_cases ht : t < κ
      · rw [if_pos ht, show min (t + 1) κ = t + 1 by omega, show min t κ = t by omega,
          Finset.sum_range_succ]
        ring
      · rw [if_neg ht, show min (t + 1) κ = min t κ by omega]
        ring

lemma cx_run0 (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (y : Fin 2 × Fin κ → Fr) (t : ℕ)
    (c : Fin κ) : runF (cxCirc ϕ a) noFault y t (0, c) = y (0, c) := (cx_run ϕ a y t c).1

lemma cx_run1 (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (y : Fin 2 × Fin κ → Fr) (c : Fin κ) :
    runF (cxCirc ϕ a) noFault y (κ ^ 3) (1, c) = y (1, c) +
      ∑ c', mulMat ϕ a c c' * y (0, c') := by
  rw [(cx_run ϕ a y _ c).2]
  have hk : 1 ≤ κ := NeZero.one_le
  have hT : min (κ ^ 3) κ = κ := by
    apply min_eq_right
    calc κ = κ ^ 1 := (pow_one κ).symm
      _ ≤ κ ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  rw [hT, sum_sh (fun c' => mulMat ϕ a c c' * y (0, c')) c]

lemma cx_impl (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) :
    ImplementsUnder ϕ (Gate.CX a) (cxCirc ϕ a) (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 2), p.2))
      (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 2), p.2)) := by
  have hinj : Function.Injective
      (fun p : Fin (Gate.CX a).nIn × Fin κ => ((⟨p.1.val, p.1.isLt⟩ : Fin 2), p.2)) := by
    intro p q h
    have h1 := congrArg (fun r : Fin 2 × Fin κ => r.1.val) h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (Fin.ext h1) h2
  have hsurj : ∀ q : Fin 2 × Fin κ, ∃ p : Fin (Gate.CX a).nIn × Fin κ,
      ((⟨p.1.val, p.1.isLt⟩ : Fin 2), p.2) = q :=
    fun q => ⟨(⟨q.1.val, q.1.isLt⟩, q.2), rfl⟩
  refine ⟨⟨hinj, ?_, hinj, ?_⟩, ?_⟩
  · ext q; simp only [cxCirc, Finset.coe_univ, Set.mem_univ, iff_true]; exact hsurj q
  · ext q; simp only [cxCirc, Finset.coe_univ, Set.mem_univ, iff_true]; exact hsurj q
  · intro x k c
    simp only [outF]
    obtain ⟨k, hk⟩ := k
    change k < 2 at hk
    have hx0 := push_apply _ hinj x (⟨0, Nat.zero_lt_two⟩, c)
    have hx1 := push_apply _ hinj x (⟨1, Nat.one_lt_two⟩, c)
    simp only [Fin.zero_eta, Fin.mk_one] at hx0 hx1
    interval_cases k
    · show runF (cxCirc ϕ a) noFault _ (κ ^ 3) (0, c) = _
      rw [cx_run0, hx0]
      simp [Gate.CX]
    · show runF (cxCirc ϕ a) noFault _ (κ ^ 3) (1, c) = _
      rw [cx_run1]
      have hx0' : ∀ c', push (fun p : Fin (Gate.CX a).nIn × Fin κ =>
          ((⟨p.1.val, p.1.isLt⟩ : Fin 2), p.2)) x (0, c') = x (⟨0, Nat.zero_lt_two⟩, c') := by
        intro c'
        have := push_apply _ hinj x (⟨0, Nat.zero_lt_two⟩, c')
        simpa only [Fin.zero_eta] using this
      simp only [hx0', hx1]
      simp [Gate.CX, map_add, mul_coord]
      ring

lemma cx_uses (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) : UsesGateSet (cxCirc ϕ a) (stdGates Fr) := by
  intro t ht
  set b : Fin κ → Fr := fun c => if t < κ then mulMat ϕ a c (c + sh t) else 0 with hb
  let apps : Fin κ → GateApp Fr (Fin 2 × Fin κ) := fun c =>
    ⟨Gate.CX (b c), ![(0, c + sh t), (1, c)], ![(0, c + sh t), (1, c)]⟩
  let back : Fin 2 × Fin κ → (Σ c, Fin (apps c).g.nIn) := fun q =>
    if q.1 = 0 then ⟨q.2 - sh t, (0 : Fin 2)⟩ else ⟨q.2, (1 : Fin 2)⟩
  let back' : Fin 2 × Fin κ → (Σ c, Fin (apps c).g.nOut) := fun q =>
    if q.1 = 0 then ⟨q.2 - sh t, (0 : Fin 2)⟩ else ⟨q.2, (1 : Fin 2)⟩
  have h1 : ∀ p : (Σ c, Fin (apps c).g.nIn), back ((apps p.1).ins p.2) = p := by
    rintro ⟨c, i⟩
    change Fin 2 at i
    fin_cases i
    · simp only [back, apps]
      simp
      exact Sigma.ext (by simp) HEq.rfl
    · simp [back, apps]
  have h2 : ∀ q : Fin 2 × Fin κ, (apps (back q).1).ins (back q).2 = q := by
    rintro ⟨l, c⟩
    fin_cases l
    · simp [back, apps]
    · simp [back, apps]
  have h1' : ∀ p : (Σ c, Fin (apps c).g.nOut), back' ((apps p.1).outs p.2) = p := by
    rintro ⟨c, i⟩
    change Fin 2 at i
    fin_cases i
    · simp only [back', apps]
      simp
      exact Sigma.ext (by simp) HEq.rfl
    · simp [back', apps]
  have h2' : ∀ q : Fin 2 × Fin κ, (apps (back' q).1).outs (back' q).2 = q := by
    rintro ⟨l, c⟩
    fin_cases l
    · simp [back', apps]
    · simp [back', apps]
  obtain ⟨hinj, hran⟩ := inj_range_of_inv _ back h1 h2
  obtain ⟨hinj', hran'⟩ := inj_range_of_inv _ back' h1' h2'
  refine ⟨κ, apps, ⟨hinj, ?_, hinj', ?_, fun _ _ _ _ => rfl, ?_⟩, fun c => Or.inl ?_⟩
  · rw [hran]; simp [cxCirc]
  · rw [hran']; simp [cxCirc]
  · intro s _ c k
    change Fin 2 at k
    fin_cases k
    · simp [apps, cx_layer0, Gate.CX]
    · simp [apps, cx_layer1, Gate.CX, hb]
  · simp [stdGates, apps]

/-! ### `CCX^a` -/

/-- The bilinear form of `(x, y) ↦ a x y` in the `ϕ`-coordinates. -/
noncomputable def bilMat (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (c c' c'' : Fin κ) : Fr :=
  ϕ.symm (a * ϕ (Pi.single c' 1) * ϕ (Pi.single c'' 1)) c

lemma bil_coord (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (x y : Fin κ → Fr) (c : Fin κ) :
    ϕ.symm (a * ϕ x * ϕ y) c = ∑ c', ∑ c'', bilMat ϕ a c c' c'' * x c' * y c'' := by
  have hx : ϕ x = ∑ c', x c' • ϕ (Pi.single c' 1) := by
    conv_lhs => rw [vec_expand x]
    simp only [map_sum, map_smul]
  rw [hx, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [mul_coord ϕ (a * ϕ (Pi.single c' 1)) y c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c'' _ => ?_
  simp only [mulMat, bilMat]
  ring

/-- The second shift `⌊t/κ⌋ mod κ`. -/
def sh1 (t : ℕ) : Fin κ := ⟨(t / κ) % κ, Nat.mod_lt _ (NeZero.pos κ)⟩

lemma sum_sq_range {M : Type} [AddCommMonoid M] (G : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (κ * m), G i = ∑ σ ∈ Finset.range m, ∑ τ ∈ Finset.range κ, G (κ * σ + τ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma sum_sh2 {M : Type} [AddCommMonoid M] (f : Fin κ → Fin κ → M) (c : Fin κ) :
    ∑ i ∈ Finset.range (κ ^ 2), f (c + sh1 i) (c + sh i) = ∑ c', ∑ c'', f c' c'' := by
  rw [sq, sum_sq_range]
  have h1 : ∀ (σ τ : ℕ) (hσ' : σ < κ) (hτ' : τ < κ),
      sh1 (κ := κ) (κ * σ + τ) = ⟨σ, hσ'⟩ ∧ sh (κ := κ) (κ * σ + τ) = ⟨τ, hτ'⟩ := by
    intro σ τ hσ' hτ'
    have hk := NeZero.pos κ
    constructor
    · ext
      simp only [sh1]
      rw [show (κ * σ + τ) / κ = σ by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hτ', zero_add]]
      exact Nat.mod_eq_of_lt hσ'
    · ext
      simp only [sh]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hτ']
  rw [← Fin.sum_univ_eq_sum_range (fun σ => ∑ τ ∈ Finset.range κ, f (c + sh1 (κ * σ + τ))
    (c + sh (κ * σ + τ))) κ]
  rw [← Equiv.sum_comp (Equiv.addLeft c) (fun c' => ∑ c'', f c' c'')]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun τ => f (c + sh1 (κ * (σ : ℕ) + τ))
    (c + sh (κ * (σ : ℕ) + τ))) κ]
  rw [← Equiv.sum_comp (Equiv.addLeft c) (fun c'' => f (Equiv.addLeft c σ) c'')]
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨e1, e2⟩ := h1 σ τ σ.isLt τ.isLt
  simp only [Equiv.coe_addLeft]
  rw [e1, e2]

/-- The `r`-ary circuit for `CCX^a`: in layer `t < κ²` the `κ` gates
`CCX^{B_{c, c+σ, c+τ}}` act on `(x_{c+σ}, y_{c+τ}, z_c)`, `(σ, τ) = (⌊t/κ⌋, t mod κ)`; later
layers are `CCX^0`. -/
noncomputable def ccxCirc (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) : Circuit Fr (Fin 3 × Fin κ) where
  T := κ ^ 3
  act _ := Finset.univ
  layer t s p := if p.1 = 2 then
    (if t < κ ^ 2 then bilMat ϕ a p.2 (p.2 + sh1 t) (p.2 + sh t) else 0) * s (0, p.2 + sh1 t) *
      s (1, p.2 + sh t) + s p else s p

lemma ccx_layer01 (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (t : ℕ) (s : Fin 3 × Fin κ → Fr)
    (l : Fin 3) (hl : l ≠ 2) (c : Fin κ) : (ccxCirc ϕ a).layer t s (l, c) = s (l, c) := by
  simp [ccxCirc, hl]

lemma ccx_layer2 (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (t : ℕ) (s : Fin 3 × Fin κ → Fr)
    (c : Fin κ) : (ccxCirc ϕ a).layer t s (2, c) =
      (if t < κ ^ 2 then bilMat ϕ a c (c + sh1 t) (c + sh t) else 0) * s (0, c + sh1 t) *
        s (1, c + sh t) + s (2, c) := by
  simp [ccxCirc]

lemma ccx_run (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (y : Fin 3 × Fin κ → Fr) (t : ℕ) :
    ∀ c : Fin κ, runF (ccxCirc ϕ a) noFault y t (0, c) = y (0, c) ∧
      runF (ccxCirc ϕ a) noFault y t (1, c) = y (1, c) ∧
      runF (ccxCirc ϕ a) noFault y t (2, c) = y (2, c) +
        ∑ i ∈ Finset.range (min t (κ ^ 2)), bilMat ϕ a c (c + sh1 i) (c + sh i) *
          y (0, c + sh1 i) * y (1, c + sh i) := by
  induction t with
  | zero =>
    intro c
    rw [runF_zero_univ _ (fun _ => rfl)]
    simp
  | succ t ih =>
    intro c
    rw [runF_succ_univ _ (fun _ => rfl)]
    refine ⟨?_, ?_, ?_⟩
    · rw [ccx_layer01 _ _ _ _ 0 (by decide)]
      exact (ih c).1
    · rw [ccx_layer01 _ _ _ _ 1 (by decide)]
      exact (ih c).2.1
    · rw [ccx_layer2, (ih c).2.2, (ih (c + sh1 t)).1, (ih (c + sh t)).2.1]
      by_cases ht : t < κ ^ 2
      · rw [if_pos ht, show min (t + 1) (κ ^ 2) = t + 1 by omega,
          show min t (κ ^ 2) = t by omega, Finset.sum_range_succ]
        ring
      · rw [if_neg ht, show min (t + 1) (κ ^ 2) = min t (κ ^ 2) by omega]
        ring

lemma ccx_run2 (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (y : Fin 3 × Fin κ → Fr) (c : Fin κ) :
    runF (ccxCirc ϕ a) noFault y (κ ^ 3) (2, c) = y (2, c) +
      ∑ c', ∑ c'', bilMat ϕ a c c' c'' * y (0, c') * y (1, c'') := by
  rw [(ccx_run ϕ a y _ c).2.2]
  have hk : 1 ≤ κ := NeZero.one_le
  have hT : min (κ ^ 3) (κ ^ 2) = κ ^ 2 :=
    min_eq_right (Nat.pow_le_pow_right hk (by norm_num))
  rw [hT, sum_sh2 (fun c' c'' => bilMat ϕ a c c' c'' * y (0, c') * y (1, c'')) c]

lemma ccx_impl (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) :
    ImplementsUnder ϕ (Gate.CCX a) (ccxCirc ϕ a) (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2))
      (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2)) := by
  have hinj : Function.Injective
      (fun p : Fin (Gate.CCX a).nIn × Fin κ => ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2)) := by
    intro p q h
    have h1 := congrArg (fun r : Fin 3 × Fin κ => r.1.val) h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (Fin.ext h1) h2
  have hsurj : ∀ q : Fin 3 × Fin κ, ∃ p : Fin (Gate.CCX a).nIn × Fin κ,
      ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2) = q :=
    fun q => ⟨(⟨q.1.val, q.1.isLt⟩, q.2), rfl⟩
  refine ⟨⟨hinj, ?_, hinj, ?_⟩, ?_⟩
  · ext q; simp only [ccxCirc, Finset.coe_univ, Set.mem_univ, iff_true]; exact hsurj q
  · ext q; simp only [ccxCirc, Finset.coe_univ, Set.mem_univ, iff_true]; exact hsurj q
  · intro x k c
    simp only [outF]
    have hx : ∀ (l : ℕ) (hl : l < 3) (c' : Fin κ), push (fun p : Fin (Gate.CCX a).nIn × Fin κ =>
        ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2)) x (⟨l, hl⟩, c') = x (⟨l, hl⟩, c') :=
      fun l hl c' => push_apply _ hinj x (⟨l, hl⟩, c')
    have hx0 : ∀ c', push (fun p : Fin (Gate.CCX a).nIn × Fin κ =>
        ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2)) x (0, c') = x (⟨0, (show (0:ℕ) < 3 by norm_num)⟩, c') :=
      fun c' => hx 0 (by norm_num) c'
    have hx1 : ∀ c', push (fun p : Fin (Gate.CCX a).nIn × Fin κ =>
        ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2)) x (1, c') = x (⟨1, (show (1:ℕ) < 3 by norm_num)⟩, c') :=
      fun c' => hx 1 (by norm_num) c'
    have hx2 : ∀ c', push (fun p : Fin (Gate.CCX a).nIn × Fin κ =>
        ((⟨p.1.val, p.1.isLt⟩ : Fin 3), p.2)) x (2, c') = x (⟨2, (show (2:ℕ) < 3 by norm_num)⟩, c') :=
      fun c' => hx 2 (by norm_num) c'
    obtain ⟨k, hk⟩ := k
    change k < 3 at hk
    interval_cases k
    · show runF (ccxCirc ϕ a) noFault _ (κ ^ 3) (0, c) = _
      rw [(ccx_run ϕ a _ _ c).1, hx0]
      simp [Gate.CCX]
    · show runF (ccxCirc ϕ a) noFault _ (κ ^ 3) (1, c) = _
      rw [(ccx_run ϕ a _ _ c).2.1, hx1]
      simp [Gate.CCX]
    · show runF (ccxCirc ϕ a) noFault _ (κ ^ 3) (2, c) = _
      rw [ccx_run2]
      simp only [hx0, hx1, hx2]
      simp [Gate.CCX, map_add, bil_coord]
      ring

lemma ccx_uses (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) :
    UsesGateSet (ccxCirc ϕ a) (stdGates Fr) := by
  intro t ht
  set b : Fin κ → Fr := fun c =>
    if t < κ ^ 2 then bilMat ϕ a c (c + sh1 t) (c + sh t) else 0 with hb
  let apps : Fin κ → GateApp Fr (Fin 3 × Fin κ) := fun c =>
    ⟨Gate.CCX (b c), ![(0, c + sh1 t), (1, c + sh t), (2, c)],
      ![(0, c + sh1 t), (1, c + sh t), (2, c)]⟩
  let back : Fin 3 × Fin κ → (Σ c, Fin (apps c).g.nIn) := fun q =>
    if q.1 = 0 then ⟨q.2 - sh1 t, (0 : Fin 3)⟩ else if q.1 = 1 then ⟨q.2 - sh t, (1 : Fin 3)⟩
    else ⟨q.2, (2 : Fin 3)⟩
  let back' : Fin 3 × Fin κ → (Σ c, Fin (apps c).g.nOut) := fun q =>
    if q.1 = 0 then ⟨q.2 - sh1 t, (0 : Fin 3)⟩ else if q.1 = 1 then ⟨q.2 - sh t, (1 : Fin 3)⟩
    else ⟨q.2, (2 : Fin 3)⟩
  have h1 : ∀ p : (Σ c, Fin (apps c).g.nIn), back ((apps p.1).ins p.2) = p := by
    rintro ⟨c, i⟩
    change Fin 3 at i
    fin_cases i
    · simp only [back, apps]
      simp
      exact Sigma.ext (by simp) HEq.rfl
    · simp only [back, apps]
      simp
      exact Sigma.ext (by simp) HEq.rfl
    · simp [back, apps]
  have h2 : ∀ q : Fin 3 × Fin κ, (apps (back q).1).ins (back q).2 = q := by
    rintro ⟨l, c⟩
    fin_cases l
    · simp [back, apps]
    · simp [back, apps]
    · simp [back, apps]
  have h1' : ∀ p : (Σ c, Fin (apps c).g.nOut), back' ((apps p.1).outs p.2) = p := by
    rintro ⟨c, i⟩
    change Fin 3 at i
    fin_cases i
    · simp only [back', apps]
      simp
      exact Sigma.ext (by simp) HEq.rfl
    · simp only [back', apps]
      simp
      exact Sigma.ext (by simp) HEq.rfl
    · simp [back', apps]
  have h2' : ∀ q : Fin 3 × Fin κ, (apps (back' q).1).outs (back' q).2 = q := by
    rintro ⟨l, c⟩
    fin_cases l
    · simp [back', apps]
    · simp [back', apps]
    · simp [back', apps]
  obtain ⟨hinj, hran⟩ := inj_range_of_inv _ back h1 h2
  obtain ⟨hinj', hran'⟩ := inj_range_of_inv _ back' h1' h2'
  refine ⟨κ, apps, ⟨hinj, ?_, hinj', ?_, fun _ _ _ _ => rfl, ?_⟩, fun c => Or.inl ?_⟩
  · rw [hran]; simp [ccxCirc]
  · rw [hran']; simp [ccxCirc]
  · intro s _ c k
    change Fin 3 at k
    fin_cases k
    · simp [apps, ccx_layer01, Gate.CCX]
    · simp [apps, ccx_layer01, Gate.CCX]
    · simp [apps, ccx_layer2, Gate.CCX, hb]
  · simp [stdGates, apps]

/-! ### Layers of `X` gates on `[1] × [κ]` -/

lemma xlayer (R : Circuit Fr (Fin 1 × Fin κ)) (t : ℕ) (hact0 : R.act t = Finset.univ)
    (hact1 : R.act (t + 1) = Finset.univ) (b : Fin κ → Fr)
    (hlayer : ∀ s c, R.layer t s (0, c) = s (0, c) + b c) :
    ∃ (m : ℕ) (apps : Fin m → GateApp Fr (Fin 1 × Fin κ)),
      LayerRealizes R t apps ∧ ∀ a, (apps a).g ∈ stdGates Fr ∨ (apps a).g.IsIdentity := by
  let apps : Fin κ → GateApp Fr (Fin 1 × Fin κ) := fun c =>
    ⟨Gate.X (b c), ![(0, c)], ![(0, c)]⟩
  let back : Fin 1 × Fin κ → (Σ c, Fin (apps c).g.nIn) := fun q => ⟨q.2, (0 : Fin 1)⟩
  let back' : Fin 1 × Fin κ → (Σ c, Fin (apps c).g.nOut) := fun q => ⟨q.2, (0 : Fin 1)⟩
  have h1 : ∀ p : (Σ c, Fin (apps c).g.nIn), back ((apps p.1).ins p.2) = p := by
    rintro ⟨c, i⟩
    change Fin 1 at i
    fin_cases i
    simp [back, apps]
  have h2 : ∀ q : Fin 1 × Fin κ, (apps (back q).1).ins (back q).2 = q := by
    rintro ⟨l, c⟩
    fin_cases l
    simp [back, apps]
  have h1' : ∀ p : (Σ c, Fin (apps c).g.nOut), back' ((apps p.1).outs p.2) = p := by
    rintro ⟨c, i⟩
    change Fin 1 at i
    fin_cases i
    simp [back', apps]
  have h2' : ∀ q : Fin 1 × Fin κ, (apps (back' q).1).outs (back' q).2 = q := by
    rintro ⟨l, c⟩
    fin_cases l
    simp [back', apps]
  obtain ⟨hinj, hran⟩ := inj_range_of_inv _ back h1 h2
  obtain ⟨hinj', hran'⟩ := inj_range_of_inv _ back' h1' h2'
  refine ⟨κ, apps, ⟨hinj, ?_, hinj', ?_, fun _ _ _ _ => rfl, ?_⟩, fun c => Or.inl ?_⟩
  · rw [hran, hact0]; simp
  · rw [hran', hact1]; simp
  · intro s _ c k
    change Fin 1 at k
    fin_cases k
    simp [apps, hlayer, Gate.X]
  · simp [stdGates, apps]

/-! ### `X^a` -/

noncomputable def xCirc (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) : Circuit Fr (Fin 1 × Fin κ) where
  T := κ ^ 3
  act _ := Finset.univ
  layer t s p := s p + (if t = 0 then ϕ.symm a p.2 else 0)

lemma x_run (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) (y : Fin 1 × Fin κ → Fr) (t : ℕ) :
    ∀ p, runF (xCirc ϕ a) noFault y t p = y p + (if 0 < t then ϕ.symm a p.2 else 0) := by
  induction t with
  | zero => intro p; rw [runF_zero_univ _ (fun _ => rfl)]; simp
  | succ t ih =>
    intro p
    rw [runF_succ_univ _ (fun _ => rfl)]
    show runF (xCirc ϕ a) noFault y t p + (if t = 0 then ϕ.symm a p.2 else 0) = _
    rw [ih p]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp
    · rw [if_pos h, if_neg (by omega), if_pos (by omega)]; ring

lemma x_impl (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) :
    ImplementsUnder ϕ (Gate.X a) (xCirc ϕ a) (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2))
      (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2)) := by
  have hinj : Function.Injective
      (fun p : Fin (Gate.X a).nIn × Fin κ => ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2)) := by
    intro p q h
    have h1 := congrArg (fun r : Fin 1 × Fin κ => r.1.val) h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (Fin.ext h1) h2
  have hsurj : ∀ q : Fin 1 × Fin κ, ∃ p : Fin (Gate.X a).nIn × Fin κ,
      ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2) = q :=
    fun q => ⟨(⟨q.1.val, q.1.isLt⟩, q.2), rfl⟩
  refine ⟨⟨hinj, ?_, hinj, ?_⟩, ?_⟩
  · ext q; simp only [xCirc, Finset.coe_univ, Set.mem_univ, iff_true]; exact hsurj q
  · ext q; simp only [xCirc, Finset.coe_univ, Set.mem_univ, iff_true]; exact hsurj q
  · intro x k c
    simp only [outF]
    have hx0 : push (fun p : Fin (Gate.X a).nIn × Fin κ =>
        ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2)) x (0, c) =
          x (⟨0, (show (0:ℕ) < 1 by norm_num)⟩, c) :=
      push_apply _ hinj x (⟨0, (show (0:ℕ) < 1 by norm_num)⟩, c)
    obtain ⟨k, hk⟩ := k
    change k < 1 at hk
    interval_cases k
    show runF (xCirc ϕ a) noFault _ (κ ^ 3) (0, c) = _
    rw [x_run, hx0, if_pos (pow_pos (NeZero.pos κ) 3)]
    simp [Gate.X, map_add]

lemma x_uses (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (a : Fq) : UsesGateSet (xCirc ϕ a) (stdGates Fr) := by
  intro t ht
  exact xlayer (xCirc ϕ a) t rfl rfl (fun c => if t = 0 then ϕ.symm a c else 0)
    (fun s c => rfl)

/-! ### `Init` -/

noncomputable def initCirc : Circuit Fr (Fin 1 × Fin κ) where
  T := κ ^ 3
  act t := if t = 0 then ∅ else Finset.univ
  layer t s := if t = 0 then 0 else s

lemma init_run (y : Fin 1 × Fin κ → Fr) (t : ℕ) :
    runF (initCirc (Fr := Fr) (κ := κ)) noFault y t = 0 := by
  induction t with
  | zero =>
    funext p
    simp [runF, initCirc, mask]
  | succ t ih =>
    funext p
    rw [Circuit.runF, ih]
    simp [initCirc, mask, noFault]

lemma init_impl (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) :
    ImplementsUnder ϕ (Gate.init : Gate Fq) (initCirc (Fr := Fr) (κ := κ))
      (fun p => ((⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt (Nat.zero_le 1)⟩ : Fin 1), p.2))
      (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2)) := by
  have hinj : Function.Injective
      (fun p : Fin (Gate.init : Gate Fq).nOut × Fin κ => ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2)) := by
    intro p q h
    have h1 := congrArg (fun r : Fin 1 × Fin κ => r.1.val) h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (Fin.ext h1) h2
  have hT : κ ^ 3 ≠ 0 := pow_ne_zero 3 (NeZero.ne κ)
  refine ⟨⟨fun p => p.1.elim0, ?_, hinj, ?_⟩, ?_⟩
  · simp only [initCirc, if_pos, Finset.coe_empty]
    exact Set.range_eq_empty_iff.mpr ⟨fun p => p.1.elim0⟩
  · ext q
    simp only [initCirc, if_neg hT, Finset.coe_univ, Set.mem_univ, iff_true]
    exact ⟨(⟨q.1.val, q.1.isLt⟩, q.2), rfl⟩
  · intro x k c
    simp only [outF, init_run]
    simp [Gate.init]

lemma init_uses : UsesGateSet (initCirc (Fr := Fr) (κ := κ)) (stdGates Fr) := by
  intro t ht
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    let apps : Fin κ → GateApp Fr (Fin 1 × Fin κ) := fun c =>
      ⟨Gate.init, Fin.elim0, ![(0, c)]⟩
    let back' : Fin 1 × Fin κ → (Σ c, Fin (apps c).g.nOut) := fun q => ⟨q.2, (0 : Fin 1)⟩
    have h1' : ∀ p : (Σ c, Fin (apps c).g.nOut), back' ((apps p.1).outs p.2) = p := by
      rintro ⟨c, i⟩
      change Fin 1 at i
      fin_cases i
      simp [back', apps]
    have h2' : ∀ q : Fin 1 × Fin κ, (apps (back' q).1).outs (back' q).2 = q := by
      rintro ⟨l, c⟩
      fin_cases l
      simp [back', apps]
    obtain ⟨hinj', hran'⟩ := inj_range_of_inv _ back' h1' h2'
    refine ⟨κ, apps, ⟨fun p => p.2.elim0, ?_, hinj', ?_, fun _ l h1 _ => absurd h1 (by
      simp [apps, Gate.init]), ?_⟩, fun c => Or.inl ?_⟩
    · simp only [initCirc, if_pos, Finset.coe_empty]
      exact Set.range_eq_empty_iff.mpr ⟨fun p => p.2.elim0⟩
    · rw [hran']; simp [initCirc]
    · intro s _ c k
      simp [initCirc, apps, Gate.init]
    · simp [stdGates, apps]
  · have ht0 : t ≠ 0 := by omega
    exact xlayer _ t (by simp [initCirc, ht0]) (by simp [initCirc]) (fun _ => 0)
      (fun s c => by simp [initCirc, ht0])

/-! ### `Term` -/

noncomputable def termCirc : Circuit Fr (Fin 1 × Fin κ) where
  T := κ ^ 3
  act t := if t < κ ^ 3 then Finset.univ else ∅
  layer _ s := s

lemma term_impl (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) :
    ImplementsUnder ϕ (Gate.term : Gate Fq) (termCirc (Fr := Fr) (κ := κ))
      (fun p => ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2))
      (fun p => ((⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt (Nat.zero_le 1)⟩ : Fin 1), p.2)) := by
  have hinj : Function.Injective
      (fun p : Fin (Gate.term : Gate Fq).nIn × Fin κ => ((⟨p.1.val, p.1.isLt⟩ : Fin 1), p.2)) := by
    intro p q h
    have h1 := congrArg (fun r : Fin 1 × Fin κ => r.1.val) h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (Fin.ext h1) h2
  have hT : 0 < κ ^ 3 := pow_pos (NeZero.pos κ) 3
  refine ⟨⟨hinj, ?_, fun p => p.1.elim0, ?_⟩, ?_⟩
  · ext q
    simp only [termCirc, if_pos hT, Finset.coe_univ, Set.mem_univ, iff_true]
    exact ⟨(⟨q.1.val, q.1.isLt⟩, q.2), rfl⟩
  · simp only [termCirc, lt_irrefl, if_false, Finset.coe_empty]
    exact Set.range_eq_empty_iff.mpr ⟨fun p => p.1.elim0⟩
  · intro x k c
    exact k.elim0

lemma term_uses : UsesGateSet (termCirc (Fr := Fr) (κ := κ)) (stdGates Fr) := by
  intro t ht
  change t < κ ^ 3 at ht
  by_cases hlast : t + 1 = κ ^ 3
  · let apps : Fin κ → GateApp Fr (Fin 1 × Fin κ) := fun c =>
      ⟨Gate.term, ![(0, c)], Fin.elim0⟩
    let back : Fin 1 × Fin κ → (Σ c, Fin (apps c).g.nIn) := fun q => ⟨q.2, (0 : Fin 1)⟩
    have h1 : ∀ p : (Σ c, Fin (apps c).g.nIn), back ((apps p.1).ins p.2) = p := by
      rintro ⟨c, i⟩
      change Fin 1 at i
      fin_cases i
      simp [back, apps]
    have h2 : ∀ q : Fin 1 × Fin κ, (apps (back q).1).ins (back q).2 = q := by
      rintro ⟨l, c⟩
      fin_cases l
      simp [back, apps]
    obtain ⟨hinj, hran⟩ := inj_range_of_inv _ back h1 h2
    refine ⟨κ, apps, ⟨hinj, ?_, fun p => p.2.elim0, ?_, fun _ l _ h2 => absurd h2 (by
      simp [apps, Gate.term]), ?_⟩, fun c => Or.inl ?_⟩
    · rw [hran]; simp [termCirc, ht]
    · simp only [termCirc, hlast, lt_irrefl, if_false, Finset.coe_empty]
      exact Set.range_eq_empty_iff.mpr ⟨fun p => p.2.elim0⟩
    · intro s _ c k
      exact k.elim0
    · simp [stdGates, apps]
  · exact xlayer _ t (by simp [termCirc, ht]) (by simp [termCirc]; omega) (fun _ => 0)
      (fun s c => by simp [termCirc])

end AdvFaultPCP.L53

open AdvFaultPCP.L53

/-- Lemma 5.3 (reduce alphabet size; arXiv:2608.16860v1, p. 54). Let `r` be a prime power,
`κ ∈ ℕ`, `q = r^κ`, and `ϕ : F_r^κ ≃ F_q` an `F_r`-linear isomorphism. For every gate
`G ∈ {Init, Term, X^*, CX^*, CCX^*}` over `q`-ary dits there is a circuit `R_G` using gate set
`{Init, Term, X^*, CX^*, CCX^*}` over `r`-ary dits, space `|N| = κ · max{m_in, m_out}` (dits
`[max{m_in, m_out}] × [κ]`) and time `T = κ³`, with `κ m_in` input dits `[m_in] × [κ]` and
`κ m_out` output dits `[m_out] × [κ]`, such that `ϕ^{⊔ m_out} ∘ R_G = G ∘ ϕ^{⊔ m_in}`
(Equation (43)). `F_q` is an extension of `F_r` of degree `κ` (`[Algebra Fr Fq]`,
`|F_q| = |F_r|^κ`). -/
theorem solution (Fr Fq : Type) [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    (κ : ℕ) (hq : Fintype.card Fq = Fintype.card Fr ^ κ) (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq)
    (g : Gate Fq) (hg : g ∈ stdGates Fq) :
    ∃ R : Circuit Fr (Fin (max g.nIn g.nOut) × Fin κ),
      UsesGateSet R (stdGates Fr) ∧ R.T = κ ^ 3 ∧
      ImplementsUnder ϕ g R (fun p => (Fin.castLE (le_max_left _ _) p.1, p.2))
        (fun p => (Fin.castLE (le_max_right _ _) p.1, p.2)) := by 
  have hκ : κ ≠ 0 := by
    rintro rfl
    have h1 : Fintype.card Fq = 1 := by rw [hq, pow_zero]
    have h2 := Fintype.one_lt_card (α := Fq)
    omega
  haveI : NeZero κ := ⟨hκ⟩
  rcases hg with (((rfl | rfl) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact ⟨initCirc, init_uses, rfl, init_impl ϕ⟩
  · exact ⟨termCirc, term_uses, rfl, term_impl ϕ⟩
  · exact ⟨xCirc ϕ a, x_uses ϕ a, rfl, x_impl ϕ a⟩
  · exact ⟨cxCirc ϕ a, cx_uses ϕ a, rfl, cx_impl ϕ a⟩
  · exact ⟨ccxCirc ϕ a, ccx_uses ϕ a, rfl, ccx_impl ϕ a⟩
