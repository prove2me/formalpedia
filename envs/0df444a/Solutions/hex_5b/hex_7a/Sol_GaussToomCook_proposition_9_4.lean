-- Prove2me | solution 1 for GaussToomCook.proposition_9_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:48:33.583579+00:00
-- url     : https://prove2.me/submissions/16e06858-e213-4b87-9343-21446e0fdc1a

import Mathlib
import Definitions.hex_37.hex_39.Def_GaussToomCook_IsEvalPoints
import Definitions.hex_8c.hex_c4.Def_GaussToomCook_vandMatrix
import Definitions.hex_bd.hex_ef.Def_GaussToomCook_IsInterpolation
import Definitions.hex_aa.hex_16.Def_GaussToomCook_IsSmithNF

namespace CoreAux

variable (P : Ideal GaussianInt) [hM : P.IsMaximal]

noncomputable section

abbrev Rl := Localization.AtPrime P

lemma unit_phi (y : P.primeCompl) : IsUnit (GaussianInt.toComplex (y : GaussianInt)) := by
  have : (y : GaussianInt) ≠ 0 := fun h => y.2 (h ▸ P.zero_mem)
  exact isUnit_iff_ne_zero.mpr (by simpa using this)

lemma unit_red (y : P.primeCompl) : IsUnit (Ideal.Quotient.mk P (y : GaussianInt)) := by
  letI := Ideal.Quotient.field P
  refine isUnit_iff_ne_zero.mpr ?_
  intro h
  exact y.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)

def phi : Rl P →+* ℂ :=
  IsLocalization.lift (M := P.primeCompl) (g := GaussianInt.toComplex) (unit_phi P)

def red : Rl P →+* (GaussianInt ⧸ P) :=
  IsLocalization.lift (M := P.primeCompl) (g := Ideal.Quotient.mk P) (unit_red P)

lemma phi_alg (x : GaussianInt) : phi P (algebraMap GaussianInt (Rl P) x) = GaussianInt.toComplex x := by
  simp [phi]

lemma red_alg (x : GaussianInt) : red P (algebraMap GaussianInt (Rl P) x) = Ideal.Quotient.mk P x := by
  simp [red]

lemma phi_inj : Function.Injective (phi P) := by
  unfold phi
  rw [IsLocalization.lift_injective_iff]
  intro x y
  rw [IsLocalization.injective (Rl P) (M := P.primeCompl) (by
    intro y hy; exact mem_nonZeroDivisors_of_ne_zero (fun h => hy (h ▸ P.zero_mem))) |>.eq_iff]
  exact GaussianInt.toComplex_inj.symm

instance : Algebra (Rl P) ℂ := (phi P).toAlgebra

lemma smul_eq (r : Rl P) (z : ℂ) : r • z = phi P r * z := by
  rw [Algebra.smul_def]; rfl

variable (n : ℕ)

def iota : (Fin n → Rl P) →ₗ[Rl P] (Fin n → ℂ) where
  toFun x j := phi P (x j)
  map_add' x y := by ext j; simp
  map_smul' r x := by ext j; simp [smul_eq]

lemma iota_inj : Function.Injective (iota P n) := by
  intro x y h
  ext j
  exact phi_inj P (congrFun h j)

def Sat (W : List (Fin n → ℂ)) : Submodule (Rl P) (Fin n → Rl P) :=
  (Submodule.span (Rl P) {v | v ∈ W}).comap (iota P n)

def rc (x : Fin n → Rl P) : Fin n → (GaussianInt ⧸ P) := fun j => red P (x j)

instance fieldQ : Field (GaussianInt ⧸ P) := Ideal.Quotient.field P

def E (W : List (Fin n → ℂ)) : Submodule (GaussianInt ⧸ P) (Fin n → (GaussianInt ⧸ P)) :=
  Submodule.span (GaussianInt ⧸ P) (rc P n '' (Sat P n W : Set (Fin n → Rl P)))


lemma rc_add (x y : Fin n → Rl P) : rc P n (x + y) = rc P n x + rc P n y := by
  ext j; simp [rc]

lemma rc_smul (t : Rl P) (x : Fin n → Rl P) : rc P n (t • x) = red P t • rc P n x := by
  ext j; simp [rc]

lemma rc_sub (x y : Fin n → Rl P) : rc P n (x - y) = rc P n x - rc P n y := by
  ext j; simp [rc]

lemma E_step_le (hP0 : P ≠ ⊥) (W : List (Fin n → ℂ)) (w : Fin n → ℂ) :
    Module.finrank (GaussianInt ⧸ P) (E P n (W ++ [w])) ≤
      Module.finrank (GaussianInt ⧸ P) (E P n W) + 1 := by
  haveI : IsDiscreteValuationRing (Rl P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain GaussianInt hP0 (Rl P)
  let A : Submodule (Rl P) (Rl P) :=
    { carrier := {a | ∃ y : Fin n → Rl P, iota P n y - a • w ∈ Submodule.span (Rl P) {v | v ∈ W}}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        refine ⟨y + z, ?_⟩
        have := Submodule.add_mem _ hy hz
        convert this using 1
        simp [add_smul]; abel
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨y, hy⟩
        refine ⟨t • y, ?_⟩
        have := Submodule.smul_mem _ t hy
        convert this using 1
        simp [smul_sub, mul_smul] }
  obtain ⟨a0, ha0⟩ := (Submodule.IsPrincipal.principal A)
  have ha0mem : a0 ∈ A := by
    have : a0 ∈ Submodule.span (Rl P) {a0} := Submodule.mem_span_singleton_self a0
    rw [← ha0] at this; exact this
  obtain ⟨y0, hy0⟩ := ha0mem
  have key : E P n (W ++ [w]) ≤ E P n W ⊔ Submodule.span (GaussianInt ⧸ P) {rc P n y0} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hx' : iota P n x ∈ Submodule.span (Rl P) (insert w {v | v ∈ W}) := by
      have : {v | v ∈ W ++ [w]} = insert w {v | v ∈ W} := by
        ext v; simp [or_comm]
      have h := hx
      simp only [Sat, Submodule.mem_comap, this] at h
      exact h
    obtain ⟨a, l, hl, hxl⟩ := Submodule.mem_span_insert.mp hx'
    have haA : a ∈ A := ⟨x, by rw [hxl]; simpa using hl⟩
    rw [ha0] at haA
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp haA
    have hz : x - t • y0 ∈ Sat P n W := by
      simp only [Sat, Submodule.mem_comap, map_sub, map_smul]
      have h1 : iota P n y0 = a0 • w + (iota P n y0 - a0 • w) := by abel
      have : iota P n x - t • iota P n y0 = l - t • (iota P n y0 - a0 • w) := by
        rw [hxl, h1]
        simp only [smul_add, smul_assoc]
        abel
      rw [this]
      exact Submodule.sub_mem _ hl (Submodule.smul_mem _ t hy0)
    have h2 : rc P n x = rc P n (x - t • y0) + red P t • rc P n y0 := by
      rw [← rc_smul, ← rc_add]; congr 1; abel
    rw [h2]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, hz, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  calc Module.finrank (GaussianInt ⧸ P) (E P n (W ++ [w]))
      ≤ Module.finrank (GaussianInt ⧸ P) (E P n W ⊔ Submodule.span (GaussianInt ⧸ P) {rc P n y0} : Submodule (GaussianInt ⧸ P) (Fin n → (GaussianInt ⧸ P))) :=
        Submodule.finrank_mono key
    _ ≤ Module.finrank (GaussianInt ⧸ P) (E P n W) +
        Module.finrank (GaussianInt ⧸ P) (Submodule.span (GaussianInt ⧸ P) {rc P n y0}) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by
        gcongr
        by_cases h0 : rc P n y0 = 0
        · rw [h0, Submodule.span_zero_singleton]; simp
        · rw [finrank_span_singleton h0]


lemma smul_cast (l : GaussianInt) (v : Fin n → ℂ) :
    GaussianInt.toComplex l • v = (algebraMap GaussianInt (Rl P) l) • v := by
  ext j; simp [smul_eq, phi_alg]

lemma E_mono_of_mem (W : List (Fin n → ℂ)) (w : Fin n → ℂ)
    (hw : w ∈ Submodule.span (Rl P) {v | v ∈ W}) :
    Module.finrank (GaussianInt ⧸ P) (E P n (W ++ [w])) ≤ Module.finrank (GaussianInt ⧸ P) (E P n W) := by
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  apply Set.image_mono
  intro x hx
  have : {v | v ∈ W ++ [w]} = insert w {v | v ∈ W} := by
    ext v; simp [or_comm]
  simp only [Sat, SetLike.mem_coe, Submodule.mem_comap, this, Submodule.span_insert_eq_span hw] at hx
  exact hx

lemma numDiv_lin (Q : GaussianInt → Prop) (a b : ℕ) (l m : GaussianInt) (prog : List GaussToomCook.Step) :
    GaussToomCook.numDiv Q (GaussToomCook.Step.lin a b l m :: prog) = GaussToomCook.numDiv Q prog := by
  classical
  have h : GaussToomCook.Step.divisor? (GaussToomCook.Step.lin a b l m) = none := rfl
  simp [GaussToomCook.numDiv, List.filterMap_cons, h]

open Classical in
lemma numDiv_div (Q : GaussianInt → Prop) (a : ℕ) (l : GaussianInt) (prog : List GaussToomCook.Step) :
    GaussToomCook.numDiv Q (GaussToomCook.Step.div a l :: prog) =
      (if Q l then 1 else 0) + GaussToomCook.numDiv Q prog := by
  have h : GaussToomCook.Step.divisor? (GaussToomCook.Step.div a l) = some l := rfl
  simp [GaussToomCook.numDiv, List.filterMap_cons, h, List.filter_cons]
  split_ifs <;> simp <;> omega

lemma run_le (hP0 : P ≠ ⊥) : ∀ (prog : List GaussToomCook.Step) (W0 W : List (Fin n → ℂ)),
    GaussToomCook.run W0 prog = some W →
    Module.finrank (GaussianInt ⧸ P) (E P n W) ≤
      Module.finrank (GaussianInt ⧸ P) (E P n W0) + GaussToomCook.numDiv (fun l => l ∈ P) prog := by
  intro prog
  induction prog with
  | nil =>
    intro W0 W h
    simp [GaussToomCook.run] at h
    subst h
    simp [GaussToomCook.numDiv]
  | cons s prog ih =>
    intro W0 W h
    simp only [GaussToomCook.run] at h
    rcases hs : s.apply W0 with _ | w
    · rw [hs] at h; simp at h
    · rw [hs] at h
      simp only at h
      have hih := ih _ _ h
      cases s with
      | lin a b l m =>
        rw [numDiv_lin]
        have hw : w ∈ Submodule.span (Rl P) {v | v ∈ W0} := by
          unfold GaussToomCook.Step.apply at hs
          rcases ha : W0[a]? with _ | v <;> rcases hb : W0[b]? with _ | u <;> simp [ha, hb] at hs
          subst hs
          rw [smul_cast P n, smul_cast P n]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_of_getElem? ha)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_of_getElem? hb)))
        have := E_mono_of_mem P n W0 w hw
        omega
      | div a l =>
        rw [numDiv_div]
        by_cases hl : l ∈ P
        · have := E_step_le P n hP0 W0 w
          simp [hl]
          omega
        · have hw : w ∈ Submodule.span (Rl P) {v | v ∈ W0} := by
            unfold GaussToomCook.Step.apply at hs
            by_cases hl0 : l = 0
            · simp [hl0] at hs
            rcases ha : W0[a]? with _ | v <;> simp [ha, hl0] at hs
            subst hs
            obtain ⟨u, hu⟩ := IsLocalization.map_units (Rl P) (⟨l, hl⟩ : P.primeCompl)
            have hphi : phi P (↑u⁻¹ : Rl P) = (GaussianInt.toComplex l)⁻¹ := by
              have h1 : phi P (↑u : Rl P) * phi P (↑u⁻¹ : Rl P) = 1 := by
                rw [← map_mul]; simp
              have h2 : phi P (↑u : Rl P) = GaussianInt.toComplex l := by
                rw [hu]; exact phi_alg P l
              rw [h2] at h1
              exact (eq_inv_of_mul_eq_one_right h1)
            have : (GaussianInt.toComplex l)⁻¹ • v = (↑u⁻¹ : Rl P) • v := by
              ext j; simp [smul_eq, hphi]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_of_getElem? ha))
          have := E_mono_of_mem P n W0 w hw
          simp [hl]
          omega

lemma E_top (W : List (Fin n → ℂ)) (h : ∀ c : Fin n, (Pi.single c 1 : Fin n → ℂ) ∈ W) :
    E P n W = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun (GaussianInt ⧸ P) (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨c, rfl⟩
  apply Submodule.subset_span
  refine ⟨Pi.single c 1, ?_, ?_⟩
  · have : iota P n (Pi.single c 1) = Pi.single c 1 := by
      ext j; by_cases hj : j = c
      · subst hj; simp [iota]
      · simp [iota, Pi.single_apply, hj]
    simp only [Sat, SetLike.mem_coe, Submodule.mem_comap, this]
    exact Submodule.subset_span (h c)
  · ext j; by_cases hj : j = c
    · subst hj; simp [rc]
    · simp [rc, Pi.single_apply, hj]

lemma E_init (A : Matrix (Fin n) (Fin n) GaussianInt) :
    Module.finrank (GaussianInt ⧸ P)
      (E P n (List.ofFn fun j c => GaussianInt.toComplex (A j c))) ≤
    Module.finrank (GaussianInt ⧸ P)
      (Submodule.span (GaussianInt ⧸ P) (Set.range fun j c => Ideal.Quotient.mk P (A j c))) := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  simp only [Sat, SetLike.mem_coe, Submodule.mem_comap] at hx
  have hset : {v | v ∈ List.ofFn fun j c => GaussianInt.toComplex (A j c)} =
      Set.range (fun j c => GaussianInt.toComplex (A j c)) := by
    ext v; simp [List.mem_ofFn]
  rw [hset] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Rl P)).mp hx
  let yrow : Fin n → Fin n → Rl P := fun i j => algebraMap GaussianInt (Rl P) (A i j)
  have hy : ∀ i, iota P n (yrow i) = fun c => GaussianInt.toComplex (A i c) := by
    intro i; ext j; simp [iota, yrow, phi_alg]
  have hx2 : x = ∑ i, c i • yrow i := by
    apply iota_inj P n
    rw [map_sum]
    simp only [map_smul, hy]
    exact hc.symm
  rw [hx2]
  have : rc P n (∑ i, c i • yrow i) = ∑ i, red P (c i) • (fun j => Ideal.Quotient.mk P (A i j)) := by
    ext j; simp [rc, yrow, red_alg, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem core (hP0 : P ≠ ⊥) (A : Matrix (Fin n) (Fin n) GaussianInt) (prog : List GaussToomCook.Step)
    (W : List (Fin n → ℂ))
    (hrun : GaussToomCook.run (List.ofFn fun j c => GaussianInt.toComplex (A j c)) prog = some W)
    (hq : ∀ c : Fin n, (Pi.single c 1 : Fin n → ℂ) ∈ W) :
    n ≤ Module.finrank (GaussianInt ⧸ P)
      (Submodule.span (GaussianInt ⧸ P) (Set.range fun j c => Ideal.Quotient.mk P (A j c)))
      + GaussToomCook.numDiv (fun l => l ∈ P) prog := by
  have h1 := run_le P n hP0 prog _ _ hrun
  have h2 := E_init P n A
  have h3 : Module.finrank (GaussianInt ⧸ P) (E P n W) = n := by
    rw [E_top P n W hq]; simp
  omega

end

end CoreAux

open GaussToomCook

theorem solution (k : ℕ) (hk : 0 < k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : IsEvalPoints k S) (prog : List Step) (hprog : IsInterpolation k S prog)
    (p : GaussianInt) (hp : Prime p)
    (U V : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) GaussianInt) (d : Fin (2 * k - 1) → GaussianInt)
    (hd : IsSmithNF (vandMatrix k S) U V d) :
    pdvdCount p d ≤ numDiv (fun l => p ∣ l) prog := by
  classical
  have hP0 : Ideal.span {p} ≠ ⊥ := by
    simpa using hp.ne_zero
  haveI hPp : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  haveI : (Ideal.span {p}).IsMaximal := Ideal.IsPrime.isMaximal hPp hP0
  set P : Ideal GaussianInt := Ideal.span {p} with hPdef
  obtain ⟨W, hrun, hq⟩ := hprog
  have hrun' : run (List.ofFn fun j c => GaussianInt.toComplex (vandMatrix k S j c)) prog = some W := hrun
  have hcore := CoreAux.core P (2 * k - 1) hP0 (vandMatrix k S) prog W hrun' hq
  have hnd : numDiv (fun l => l ∈ P) prog = numDiv (fun l => p ∣ l) prog := by
    congr 1; funext l; simp [hPdef, Ideal.mem_span_singleton]
  rw [hnd] at hcore
  letI : Field (GaussianInt ⧸ P) := CoreAux.fieldQ P
  set Ab : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) (GaussianInt ⧸ P) :=
    (vandMatrix k S).map (Ideal.Quotient.mk P) with hAb
  have hr : Module.finrank (GaussianInt ⧸ P)
      (Submodule.span (GaussianInt ⧸ P) (Set.range fun j c => Ideal.Quotient.mk P (vandMatrix k S j c)))
      = Ab.rank := by
    rw [Matrix.rank_eq_finrank_span_row]; rfl
  obtain ⟨hU, hV, hUV, -⟩ := hd
  have hmap := congrArg (fun M => M.map (Ideal.Quotient.mk P)) hUV
  simp only [Matrix.map_mul] at hmap
  rw [Matrix.diagonal_map (by simp)] at hmap
  have hU' : IsUnit (U.map (Ideal.Quotient.mk P)).det := by
    have := hU.map (Ideal.Quotient.mk P)
    rw [RingHom.map_det] at this; exact this
  have hV' : IsUnit (V.map (Ideal.Quotient.mk P)).det := by
    have := hV.map (Ideal.Quotient.mk P)
    rw [RingHom.map_det] at this; exact this
  have hrank : Ab.rank = Fintype.card {i // Ideal.Quotient.mk P (d i) ≠ 0} := by
    rw [← Matrix.rank_diagonal, ← hmap, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV',
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU']
  have hcard : Fintype.card {i // Ideal.Quotient.mk P (d i) ≠ 0} =
      (Finset.univ.filter fun i => ¬ p ∣ d i).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp [Ideal.Quotient.eq_zero_iff_mem, hPdef, Ideal.mem_span_singleton]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k - 1)))) (fun i => p ∣ d i)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  unfold pdvdCount
  omega
