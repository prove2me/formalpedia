-- Prove2me | solution 1 for AdvFaultPCP.lemma_3_12
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T09:10:10.201604+00:00
-- url     : https://prove2.me/submissions/d4cdcaaa-b56d-4797-9ba4-65ea0c8401a8

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP Circuit

namespace L312Dis

/-- The zero code `⊥ ⊆ 𝔽₂^1` with its (unique) encoding map from `𝔽₂^0`. -/
noncomputable def enc0 : (Fin 0 → ZMod 2) ≃ₗ[ZMod 2] (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) :=
  LinearEquiv.ofSubsingleton _ _

lemma enc0_eq (x : Fin 0 → ZMod 2) : ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
    Fin 1 → ZMod 2) = 0 :=
  (Submodule.mem_bot _).1 (enc0 x).2

lemma dist_bot (d : ℝ) : DistAtLeast (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) d := by
  intro c hc hne
  exact absurd ((Submodule.mem_bot _).1 hc) hne

/-- The decoder: `Term` on the single dit, then `Init`. -/
def decT : Circuit (ZMod 2) (Fin 1) where
  T := 2
  act := fun t => if t = 1 then ∅ else Finset.univ
  layer := fun _ _ => 0

lemma decT_act0 : decT.act 0 = Finset.univ := by simp [decT]
lemma decT_act1 : decT.act 1 = ∅ := by simp [decT]
lemma decT_act2 : decT.act 2 = Finset.univ := by simp [decT]

lemma decT_uses : UsesGateSet decT ({Gate.init, Gate.term} : Set (Gate (ZMod 2))) := by
  intro t ht
  have ht' : t < 2 := ht
  interval_cases t
  · -- layer 1: `Term` on dit 0
    refine ⟨1, fun _ => ⟨Gate.term, fun _ => 0, Fin.elim0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨a, i⟩ ⟨b, j⟩ _
      have hab : a = b := Subsingleton.elim _ _
      subst hab
      have hi : (i : ℕ) < 1 := i.isLt
      have hj : (j : ℕ) < 1 := j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rfl
    · rw [decT_act0, Finset.coe_univ]
      apply Set.eq_univ_of_forall
      intro j
      exact ⟨⟨0, ⟨0, by decide⟩⟩, Subsingleton.elim _ _⟩
    · rintro ⟨a, i⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · rw [decT_act1, Finset.coe_empty]
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨⟨a, i⟩, _⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · intro a l _ h2
      exact absurd h2 (Nat.not_lt_zero _)
    · intro s _ a k
      exact absurd k.isLt (Nat.not_lt_zero _)
    · intro a
      exact Or.inl (Or.inr rfl)
  · -- layer 2: `Init` on dit 0
    refine ⟨1, fun _ => ⟨Gate.init, Fin.elim0, fun _ => 0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨a, i⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · rw [decT_act1, Finset.coe_empty]
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨⟨a, i⟩, _⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · rintro ⟨a, i⟩ ⟨b, j⟩ _
      have hab : a = b := Subsingleton.elim _ _
      subst hab
      have hi : (i : ℕ) < 1 := i.isLt
      have hj : (j : ℕ) < 1 := j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rfl
    · rw [decT_act2, Finset.coe_univ]
      apply Set.eq_univ_of_forall
      intro j
      exact ⟨⟨0, ⟨0, by decide⟩⟩, Subsingleton.elim _ _⟩
    · intro a l h1 _
      exact absurd h1 (Nat.not_lt_zero _)
    · intro s _ a k
      rfl
    · intro a
      exact Or.inl (Or.inl rfl)

lemma decT_run2 (Fa : Fault (ZMod 2) (Fin 1)) (y : Fin 1 → ZMod 2) :
    decT.runF Fa y 2 = mask (decT.act 2) (Fa 1 (mask (decT.act 2) 0)) := rfl

/-- `Term ; Init` is a radius-`λ` decoder of the zero code for every `λ`. -/
lemma decT_radius (lam : ℝ) :
    IsRadiusDecoder (fun x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2)) lam decT id id := by
  refine ⟨⟨Function.injective_id, ?_, Function.injective_id, ?_⟩, ?_, ?_⟩
  · rw [decT_act0, Finset.coe_univ, Set.range_id]
  · rw [show decT.T = 2 from rfl, decT_act2, Finset.coe_univ, Set.range_id]
  · intro x
    refine ⟨fun x => x, rfl, ?_⟩
    funext i
    show decT.runF noFault (push id (((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2))) 2 (id i) = ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2) i
    rw [decT_run2, enc0_eq]
    simp [mask, noFault, decT_act2]
  · intro x y _ Fa hav
    refine ⟨_, ⟨fun x => x, rfl, rfl⟩, ?_⟩
    intro E hE hsub
    have hpos : 0 < E.card := by
      have : (1 : ℝ) ≤ E.card := hE
      exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hsupp := hsub (Finset.mem_coe.mpr hi)
    apply hsupp
    -- the output is `0`, since the fault does not act at timestep 2
    have hnot : (i, 2) ∉ decT.faultSupp Fa := by
      intro hmem
      apply hav (({i} : Finset (Fin 1)).image (fun j => (j, 2)))
        ⟨2, by norm_num, le_rfl, {i}, by simp [atLeast], rfl⟩
      intro p hp
      simp only [Finset.coe_image, Finset.coe_singleton, Set.image_singleton,
        Set.mem_singleton_iff] at hp
      rw [hp]
      exact hmem
    have hfa : Fa 1 0 i = 0 := by
      by_contra hne
      apply hnot
      refine ⟨by norm_num, le_rfl, by rw [decT_act2]; exact Finset.mem_univ _, 0, fun _ _ => rfl, ?_⟩
      exact hne
    show decT.runF Fa (push id y) 2 (id i) - ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2) i = 0
    rw [decT_run2, enc0_eq, decT_act2]
    have hm : mask (Finset.univ : Finset (Fin 1)) (0 : Fin 1 → ZMod 2) = 0 := by
      funext j; simp [mask]
    rw [hm]
    simp only [mask, Finset.mem_univ, if_true, id, Pi.zero_apply, sub_zero]
    exact hfa


/-- With the all-ones input word and the fault that sets every dit to `1` at every timestep, every
output dit of any circuit reads `1` (if `T = 0` the output dits are input dits). -/
lemma out_one {N' ι : Type} (R : Circuit (ZMod 2) N') (ein eout : ι → N')
    (hIO : R.IOLabels ein eout) (j : ι) :
    R.outF (fun _ _ _ => (1 : ZMod 2)) ein eout (fun _ => 1) j = 1 := by
  have hmem : eout j ∈ R.act R.T := by
    have : eout j ∈ Set.range eout := ⟨j, rfl⟩
    rw [hIO.2.2.2] at this
    exact this
  unfold Circuit.outF
  generalize hT : R.T = T at hmem ⊢
  cases T with
  | zero =>
    have hin : eout j ∈ Set.range ein := by rw [hIO.2.1]; exact hmem
    have hin' : ∃ i, ein i = eout j := hin
    show mask (R.act 0) (push ein (fun _ => 1)) (eout j) = 1
    simp only [mask, hmem, if_true, push, dif_pos hin']
  | succ t =>
    show mask (R.act (t + 1)) ((fun _ _ _ => (1 : ZMod 2)) t (mask (R.act (t + 1))
      (R.layer t (R.runF (fun _ _ _ => (1 : ZMod 2)) (push ein (fun _ => 1)) t)))) (eout j) = 1
    simp only [mask, hmem, if_true]

end L312Dis

open L312Dis

theorem solution : ¬ (∀ {F : Type} [Field F] [Fintype F] (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (kin kout : Fin u → ℕ) (Cin Cout : Fin u → Submodule F (Fin n → F))
    (Encin : ∀ i, (Fin (kin i) → F) ≃ₗ[F] Cin i) (Encout : ∀ i, (Fin (kout i) → F) ≃ₗ[F] Cout i)
    (hCin : ∀ i, DistAtLeast (Cin i) (d : ℝ)) (hCout : ∀ i, DistAtLeast (Cout i) (d : ℝ)),
    (∀ η : ℝ, 1 < η → TensorTestable η →
      ∀ lamIn lamRun lamOut lamDet : ℝ, 0 < lamIn → 0 < lamRun → 0 < lamOut → 0 < lamDet →
      lamIn = (d : ℝ) ^ u / 2 →
      lamRun ≤ (d : ℝ) ^ u * rho η u n d / (32 * (u : ℝ) ^ 2 * (n : ℝ) ^ 7) →
      lamOut = 8 * (u : ℝ) ^ 2 * (n : ℝ) ^ 4 / rho η u n d * lamRun →
      lamDet = (u : ℝ) ^ 2 * (n : ℝ) ^ 4 * lamRun →
      ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein eout : (Fin u → Fin n) → N')
        (Edet : Finset N') (Tdet : Finset ℕ),
        UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ (u + 1) * n ^ u ∧
        R.T ≤ 16 * u ^ 2 * n ^ 2 ∧ Tdet ⊆ Finset.Icc 1 R.T ∧
        IsFDGadget R ein eout (perStep (atLeast lamRun) R.T)
          ⟨tensorEnc kin (fun _ => n) (fun i x => (Encin i x : Fin n → F)), atLeast lamIn⟩
          ⟨tensorEnc kout (fun _ => n) (fun i x => (Encout i x : Fin n → F)), atLeast lamOut⟩
          (detFamily R.T (fun t => if t ∈ Tdet then Edet else ∅) lamDet)
          {fun (x : ((i : Fin u) → Fin (kin i)) → F) (κ : (i : Fin u) → Fin (kout i)) =>
            if h : ∀ i, (κ i : ℕ) < kin i then x (fun i => ⟨κ i, h i⟩) else 0} ∧
        IsMending R ein eout (perStep (atLeast lamRun) R.T)
          ⟨tensorEnc kout (fun _ => n) (fun i x => (Encout i x : Fin n → F)), atLeast lamOut⟩
          (detFamily R.T (fun t => if t ∈ Tdet then Edet else ∅) lamDet)
          {fun (x : ((i : Fin u) → Fin (kin i)) → F) (κ : (i : Fin u) → Fin (kout i)) =>
            if h : ∀ i, (κ i : ℕ) < kin i then x (fun i => ⟨κ i, h i⟩) else 0}) ∧
    (∀ (lamDec : ℝ), 1 ≤ lamDec → ∀ (NDec : Type) [Fintype NDec] (TDec : ℕ) (GDec : Set (Gate F))
      (DecIn DecOut : Fin u → Circuit F NDec) (dinIn doutIn dinOut doutOut : Fin u → Fin n → NDec),
      (∀ i, IsRadiusDecoder (fun x => (Encin i x : Fin n → F)) lamDec (DecIn i) (dinIn i)
          (doutIn i) ∧ (DecIn i).T = TDec ∧ UsesGateSet (DecIn i) GDec) →
      (∀ i, IsRadiusDecoder (fun x => (Encout i x : Fin n → F)) lamDec (DecOut i) (dinOut i)
          (doutOut i) ∧ (DecOut i).T = TDec ∧ UsesGateSet (DecOut i) GDec) →
      ∀ lamIn lamRun lamOut : ℝ, 0 < lamIn → 0 < lamRun → 0 < lamOut →
      lamIn = (lamDec / 2) ^ u →
      lamRun ≤ 1 / ((n : ℝ) ^ 5 * TDec) * ((lamDec ^ 2 / n) / 2 ^ (u + 8)) ^ u →
      lamOut = (2 ^ (u + 4) / (lamDec / n)) ^ u * n * TDec * lamRun →
      ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein eout : (Fin u → Fin n) → N'),
        UsesGateSet R (initTermCXGates F ∪ GDec) ∧
        Fintype.card N' ≤ max (n ^ (u - 1) * Fintype.card NDec) (2 * n ^ u) ∧
        R.T ≤ 2 * u ^ 2 * TDec + 8 * u * n ^ 2 ∧
        IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
          ⟨tensorEnc kin (fun _ => n) (fun i x => (Encin i x : Fin n → F)), atLeast lamIn⟩
          ⟨tensorEnc kout (fun _ => n) (fun i x => (Encout i x : Fin n → F)), atLeast lamOut⟩
          {fun (x : ((i : Fin u) → Fin (kin i)) → F) (κ : (i : Fin u) → Fin (kout i)) =>
            if h : ∀ i, (κ i : ℕ) < kin i then x (fun i => ⟨κ i, h i⟩) else 0})) := by
  intro h
  classical
  have h2 := (h (F := ZMod 2) 1 1 1 le_rfl le_rfl le_rfl (fun _ => 0) (fun _ => 0) (fun _ => ⊥)
    (fun _ => ⊥) (fun _ => enc0) (fun _ => enc0) (fun _ => dist_bot _) (fun _ => dist_bot _)).2
  obtain ⟨N', _, R, ein, eout, -, hcard, -, hFT⟩ :=
    h2 10000 (by norm_num) (Fin 1) 2 {Gate.init, Gate.term} (fun _ => decT) (fun _ => decT)
      (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id)
      (fun _ => ⟨decT_radius _, rfl, decT_uses⟩) (fun _ => ⟨decT_radius _, rfl, decT_uses⟩)
      5000 3 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  have hcard2 : Fintype.card N' ≤ 2 := by simpa using hcard
  let x : ((i : Fin 1) → Fin ((fun _ => 0) i)) → ZMod 2 := fun _ => 0
  let y : (Fin 1 → Fin 1) → ZMod 2 := fun _ => 1
  let Fa : Fault (ZMod 2) N' := fun _ _ _ => 1
  have henc : ∀ z : ((i : Fin 1) → Fin ((fun _ => 0) i)) → ZMod 2,
      tensorEnc (fun _ => 0) (fun _ => 1)
        (fun i x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) : Fin 1 → ZMod 2)) z
        = 0 := by
    intro z
    funext j
    exact Finset.sum_eq_zero (fun m _ => absurd (m 0).isLt (Nat.not_lt_zero _))
  have hdevIn : IsDev (atLeast (5000 : ℝ))
      {tensorEnc (fun _ => 0) (fun _ => 1)
        (fun i x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) : Fin 1 → ZMod 2)) x}
      y := by
    refine ⟨_, rfl, ?_⟩
    intro E hE _
    have h1 : E.card ≤ 1 := by
      have := Finset.card_le_univ E
      simpa using this
    have h2 : (5000 : ℝ) ≤ E.card := hE
    have h3 : (E.card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  have havoid : Avoids (perStep (atLeast 3) R.T) (R.faultSupp Fa) := by
    intro E hE _
    obtain ⟨t, _, _, E0, hE0, rfl⟩ := hE
    have h1 : E0.card ≤ 2 := le_trans (Finset.card_le_univ E0) hcard2
    have h2 : (3 : ℝ) ≤ E0.card := hE0
    have h3 : (E0.card : ℝ) ≤ 2 := by exact_mod_cast h1
    linarith
  have hdev := hFT.2.2 x y hdevIn Fa havoid
  obtain ⟨c, hc, hav⟩ := hdev
  obtain ⟨o, ho, rfl⟩ := hc
  let p : Fin 1 → Fin 1 := fun _ => 0
  have hout : R.outF Fa ein eout y p = 1 := out_one R ein eout hFT.1 p
  apply hav {p}
  · simp only [atLeast, Set.mem_setOf_eq, Finset.card_singleton]
    norm_num
  · intro q hq
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hq
    subst hq
    show R.outF Fa ein eout y p - (tensorEnc (fun _ => 0) (fun _ => 1)
      (fun i x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) : Fin 1 → ZMod 2)) (o x)) p ≠ 0
    rw [hout, henc]
    decide
