-- Prove2me | solution 1 for UpperTheory.V.Pa.Core.piSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:56:01.976467+00:00
-- url     : https://prove2.me/submissions/6067f939-148a-4725-a950-34bfa6461c88

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_e3.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpoCo
import Definitions.hex_53.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PiSurj
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_32.hex_e5.Thm_P2M_UpperTheory_V_Pa_Lim__o0_surj_9374d09792d7
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_0e.hex_f8.Thm_UpperTheory_V_Alg_co_surj
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap
import Theorems.hex_b2.hex_da.Thm_UpperTheory_V_Pa_Core_spoCo
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
private theorem mem_iff {O : Type} [CommRing O] [IsLocalRing O] {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R]
    [CommRing R'] [Algebra O R'] [IsCO O R'] (f : R →ₐ[O] R') (y : R) :
    f y ∈ maximalIdeal R' ↔ y ∈ maximalIdeal R := by
  rw [← res_eq_zero_iff O, res_map, res_eq_zero_iff]
private theorem surj_of_gen {O : Type} [CommRing O] [IsLocalRing O] {R B C : Type} [CommRing R] [Algebra O R] [IsCO O R]
    [CommRing B] [Algebra O B] [IsCO O B] [CommRing C] [Algebra O C] [IsCO O C] [Algebra B C] [IsScalarTower O B C]
    (f : R →ₐ[O] C) (S : Set B) (U : Set C) (hS : GenBy O S) (hU : Algebra.adjoin B U = ⊤)
    (h1 : ∀ b ∈ S, algebraMap B C b ∈ f.range) (h2 : ∀ c ∈ U, c ∈ f.range) : Function.Surjective f := by
  have hmB : ∀ y : B, algebraMap B C y ∈ maximalIdeal C ↔ y ∈ maximalIdeal B := fun y => by
    simpa using mem_iff (IsScalarTower.toAlgHom O B C) y
  have hpow : ∀ N (y : B), y ∈ maximalIdeal B ^ N → algebraMap B C y ∈ maximalIdeal C ^ N := by
    intro N y hy
    have hle : Ideal.map (algebraMap B C) (maximalIdeal B) ≤ maximalIdeal C := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      exact (hmB z).2 hz
    have h1' : algebraMap B C y ∈ Ideal.map (algebraMap B C) (maximalIdeal B ^ N) :=
      Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_pow] at h1'
    exact Ideal.pow_right_mono hle N h1'
  have hadj : Algebra.adjoin O S ≤ (f.range).comap (IsScalarTower.toAlgHom O B C) := by
    rw [Algebra.adjoin_le_iff]
    intro b hb
    simpa using h1 b hb
  let P : Subalgebra B C :=
    { carrier := {c | ∀ N, ∃ r, c - f r ∈ maximalIdeal C ^ N}
      mul_mem' := by
        intro a b ha hb N
        obtain ⟨r1, hr1⟩ := ha N
        obtain ⟨r2, hr2⟩ := hb N
        refine ⟨r1 * r2, ?_⟩
        have e : a * b - f (r1 * r2) = (a - f r1) * b + f r1 * (b - f r2) := by
          rw [map_mul]
          ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr1) (Ideal.mul_mem_left _ _ hr2)
      add_mem' := by
        intro a b ha hb N
        obtain ⟨r1, hr1⟩ := ha N
        obtain ⟨r2, hr2⟩ := hb N
        refine ⟨r1 + r2, ?_⟩
        have e : a + b - f (r1 + r2) = (a - f r1) + (b - f r2) := by
          rw [map_add]
          ring
        rw [e]
        exact Ideal.add_mem _ hr1 hr2
      algebraMap_mem' := by
        intro b N
        obtain ⟨a, ha, hba⟩ := hS N b
        have ha' := hadj ha
        rw [Subalgebra.mem_comap, AlgHom.mem_range] at ha'
        obtain ⟨r, hr⟩ := ha'
        refine ⟨r, ?_⟩
        have hr' : f r = algebraMap B C a := by simpa using hr
        rw [hr', ← map_sub]
        exact hpow N _ hba }
  have hUP : Algebra.adjoin B U ≤ P := by
    rw [Algebra.adjoin_le_iff]
    intro c hc N
    obtain ⟨r, hr⟩ := (AlgHom.mem_range f).1 (h2 c hc)
    exact ⟨r, by rw [hr, sub_self]; exact Ideal.zero_mem _⟩
  have hall : ∀ c : C, ∀ N, ∃ r, c - f r ∈ maximalIdeal C ^ N := by
    intro c
    have hc : c ∈ Algebra.adjoin B U := by
      rw [hU]
      exact Algebra.mem_top
    exact hUP hc
  apply co_surj O R C f
  intro m hm
  obtain ⟨r, hr⟩ := hall m 2
  have hfr : f r ∈ maximalIdeal C := by
    have e : m - (m - f r) = f r := by ring
    rw [← e]
    exact Ideal.sub_mem _ hm (Ideal.pow_le_self two_ne_zero hr)
  have hrm : r ∈ maximalIdeal R := (mem_iff f r).1 hfr
  have e : m = f r + (m - f r) := by ring
  rw [e]
  exact Submodule.add_mem_sup (Ideal.mem_map_of_mem f hrm) hr
private theorem lam_comap {n : ℕ} {A G H : Type} [CommRing A] [Group G] [Group H] (D : GDet n A G) (φ : H →* G)
    (i : ℕ) (g : H) : (D.comap φ).lam i (MonoidAlgebra.single g 1) = D.lam i (MonoidAlgebra.single (φ g) 1) := by
  have e : (MonoidAlgebra.mapDomainRingHom (Polynomial A) φ)
      (MonoidAlgebra.single 1 Polynomial.X - (MonoidAlgebra.mapRingHom H Polynomial.C) (MonoidAlgebra.single g 1))
      = MonoidAlgebra.single 1 Polynomial.X
        - (MonoidAlgebra.mapRingHom G Polynomial.C) (MonoidAlgebra.single (φ g) 1) := by
    rw [map_sub]
    simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  simp only [GDet.lam, GDet.chi, GDet.comap, MonoidHom.coe_comp, Function.comp_apply]
  exact congrArg (fun y => (-1) ^ i * ((D.D (Polynomial A)) y).coeff (n - i)) e
private theorem lam_map {n : ℕ} {A B G : Type} [CommRing A] [CommRing B] [Group G] (D : GDet n A G) (f : A →+* B)
    (i : ℕ) (g : G) : (D.map f).lam i (MonoidAlgebra.single g 1) = f (D.lam i (MonoidAlgebra.single g 1)) := by
  have := ((UpperTheory.V.CA.d_gmap D).2.2.1 f (MonoidAlgebra.single g 1)).2 i
  rwa [MonoidAlgebra.mapRingHom_single, map_one] at this
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
namespace UpperTheory.V.Pa.Core
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (r : Resid G0.frame O n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (u : Pair r B) (J : Ideal B) (D : ℕ) (A : TWAut u J Unit D T) (W : RRObj Λ A) (m : RMaps W), Adapted T (r := r) → GenBy O (pairVals u ∪ {(A.b.lam (MvPowerSeries.X (.inl ())))}) → Function.Surjective m.π := by
  intro l _ L G0 T Λ n O _ _ _ _ _ r B _ _ _ u J D A W m hAd hgen
  letI := W.ring
  letI := W.alg
  haveI := W.co
  obtain ⟨⟨hco, -, -, hadj⟩, -⟩ := spoCo l L G0 T Λ n O r B u J D A hAd
  haveI := hco
  obtain ⟨hD, hψ, -, hU, -⟩ := m.π_maps
  have hsurj : Function.Surjective (Λ.h.p₀.comp (πo0 Λ)) :=
    (Glob.Hom.p₀_surj Λ.h).comp (Lim.πo0_surj Λ)
  refine surj_of_gen (O := O) m.π _ _ hgen hadj ?_ ?_
  · intro b hb
    rcases hb with (⟨i, g, rfl⟩ | ⟨v, i, g, rfl⟩) | hb
    · obtain ⟨h, rfl⟩ := hsurj g
      refine (AlgHom.mem_range _).2 ⟨W.t.D.lam i (MonoidAlgebra.single h 1), ?_⟩
      have e := congrArg (fun E => E.lam i (MonoidAlgebra.single h 1)) hD
      simp only [lam_map, lam_comap] at e
      exact e
    · refine (AlgHom.mem_range _).2 ⟨↑(W.t.ψ v i g), ?_⟩
      have e := congrArg (fun χ => ((χ g : (Spo A)ˣ) : Spo A)) (hψ v i)
      simpa using e
    · rw [Set.mem_singleton_iff] at hb
      subst hb
      refine (AlgHom.mem_range _).2 ⟨m.s (MvPowerSeries.C (MvPowerSeries.X (Sum.inl ()))), ?_⟩
      rw [m.π_s]
      simp
  · rintro c ⟨p, rfl⟩
    exact (AlgHom.mem_range _).2 ⟨W.t.U p.1 p.2, hU p.1 p.2⟩
end UpperTheory.V.Pa.Core
