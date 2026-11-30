-- Prove2me | solution 1 for UpperTheory.V.Pa.Core.rmapsEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:56:03.950582+00:00
-- url     : https://prove2.me/submissions/23a28d54-7439-46e0-b4b7-b84ae43d63bd

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_8e.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SinfExt
import Definitions.hex_94.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_TupNOfRep
import Definitions.hex_36.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_LamComap
import Definitions.hex_e3.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpoCo
import Definitions.hex_ad.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_RmapsEx
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_37.hex_9e.Thm_UpperTheory_V_Pa_Core_sinfExt
import Theorems.hex_b2.hex_da.Thm_UpperTheory_V_Pa_Core_spoCo
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Pa_Core_tupN
import Theorems.hex_5f.hex_87.Thm_UpperTheory_V_Pa_Core_tupPi
import Theorems.hex_d0.hex_86.Thm_UpperTheory_V_Pa_Til_algebraMap_eq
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
private theorem rm_ext {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    {D q n : ℕ} {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R']
    (s : Sinf O Unit D q n →ₐ[O] R) (ρ : R →ₐ[O] R') (g : Sinf O Unit D q n →ₐ[O] R')
    (ha : ∀ k, s (MvPowerSeries.C (MvPowerSeries.X k)) ∈ maximalIdeal R) (hy : ∀ p, s (MvPowerSeries.X p) ∈ maximalIdeal R)
    (ea : ∀ k, g (MvPowerSeries.C (MvPowerSeries.X k)) = ρ (s (MvPowerSeries.C (MvPowerSeries.X k))))
    (ey : ∀ p, g (MvPowerSeries.X p) = ρ (s (MvPowerSeries.X p))) (z : Sinf O Unit D q n) : ρ (s z) = g z := by
  have hm : ∀ x ∈ maximalIdeal R, ρ x ∈ maximalIdeal R' := by
    intro x hx
    rw [← res_eq_zero_iff O R', res_map, res_eq_zero_iff O R]
    exact hx
  obtain ⟨f, -, huniq⟩ := sinfExt O D q n R' (fun k => g (MvPowerSeries.C (MvPowerSeries.X k)))
    (fun p => g (MvPowerSeries.X p))
    (fun k => by rw [ea]; exact hm _ (ha k)) (fun p => by rw [ey]; exact hm _ (hy p))
  have h1 : ρ.comp s = f := huniq _ ⟨fun k => (ea k).symm, fun p => (ey p).symm⟩
  have h2 : g = f := huniq _ ⟨fun _ => rfl, fun _ => rfl⟩
  exact (DFunLike.congr_fun (h1.trans h2.symm) z : _)
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
namespace UpperTheory.V.Pa.Core
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (r : Resid G0.frame O n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (u : Pair r B) (J : Ideal B) (D : ℕ) (A : TWAut u J Unit D T) (W : RRObj Λ A), Adapted T (r := r) → Nonempty (RMaps W) := by
  intro l _ L G0 T Λ n O _ _ _ _ _ r B _ _ _ u J D A W hT
  haveI : IsAdicComplete (maximalIdeal O) O := IsCoef.complete (l := l)
  have hw : ∀ k : Fin D, (algebraMap O W.R) (A.b.wt.c k) *
      ↑((W.t.ψ (A.b.wt.v k) (A.b.wt.i k)) (A.b.wt.γ k)) - 1 ∈ maximalIdeal W.R := by
    intro k
    rw [← res_eq_zero_iff O W.R, map_sub, map_mul, AlgHom.commutes, map_one,
      (W.t.psi _ _).red, ResidueField.algebraMap_eq, A.b.wt_res, sub_self]
  obtain ⟨s, ⟨hsa, hsy⟩, -⟩ := sinfExt O D T.q n W.R
    (Sum.elim (fun _ => W.t.s) (fun k => (algebraMap O W.R) (A.b.wt.c k) *
      ↑((W.t.ψ (A.b.wt.v k) (A.b.wt.i k)) (A.b.wt.γ k)) - 1))
    (fun p => W.t.y p.1 p.2)
    (by rintro (_ | k); exacts [W.t.s_mem, hw k]) (fun p => W.t.y_mem _ _)
  have hsm : ∀ k, s (MvPowerSeries.C (MvPowerSeries.X k)) ∈ maximalIdeal W.R := by
    rintro (_ | k)
    · rw [hsa]; exact W.t.s_mem
    · rw [hsa]; exact hw k
  have hym : ∀ p, s (MvPowerSeries.X p) ∈ maximalIdeal W.R := fun p => by
    rw [hsy]; exact W.t.y_mem _ _
  have hρ : ∀ N, ∃ f : W.R →ₐ[O] (A.A N).R, W.t.Maps f.toRingHom ((A.A N).p.D.comap (πN0 Λ N))
      (A.A N).p.ψ ((A.A N).s (MvPowerSeries.C (MvPowerSeries.X (Sum.inl ())))) (A.A N).U
      (fun j i => (A.A N).s (MvPowerSeries.X (j, i))) := by
    intro N
    obtain ⟨t, hD, hψ, hs, hU, hy⟩ := tupN l L G0 T Λ n O r B u J D A hT N
    obtain ⟨f, hf, -⟩ := W.univ _ t
    rw [hD, hψ, hs, hU, hy] at hf
    exact ⟨f, hf⟩
  choose ρ hρ using hρ
  haveI : IsCO O (Spo A) := (spoCo l L G0 T Λ n O r B u J D A hT).1.1
  obtain ⟨t, hD, hψ, hs, hU, hy⟩ := tupPi l L G0 T Λ n O r B u J D A
  obtain ⟨π, hπ, -⟩ := W.univ _ t
  rw [hD, hψ, hs, hU, hy] at hπ
  refine ⟨⟨s, hsa (Sum.inl ()), fun k => hsa (Sum.inr k), fun j i => hsy (j, i), ρ, hρ, ?_, π, hπ, ?_⟩⟩
  · intro N z
    refine rm_ext s (ρ N) (A.A N).s hsm hym ?_ ?_ z
    · rintro (_ | k)
      · rw [hsa]; exact (hρ N).2.2.1.symm
      · rw [hsa, Sum.elim_inr, (A.A N).s_w k, map_sub, map_mul, AlgHom.commutes, map_one]
        have := congrArg (fun χ => ((χ (A.b.wt.γ k) : (A.A N).Rˣ) : (A.A N).R))
          ((hρ N).2.1 (A.b.wt.v k) (A.b.wt.i k))
        simp only [pushCh, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe] at this
        rw [← this]
        rfl
    · intro p
      rw [hsy]
      exact ((hρ N).2.2.2.2 p.1 p.2).symm
  · intro z
    refine rm_ext s π ((IsScalarTower.toAlgHom O B (Spo A)).comp (A.b.lam.comp (rm_cc O D T.q n)))
      hsm hym ?_ ?_ z
    · rintro (_ | k)
      · rw [hsa]
        refine Eq.trans ?_ hπ.2.2.1.symm
        simp [rm_cc, MvPowerSeries.constantCoeff_C]
      · rw [hsa, Sum.elim_inr, map_sub, map_mul, AlgHom.commutes, map_one]
        have := congrArg (fun χ => ((χ (A.b.wt.γ k) : (Spo A)ˣ) : Spo A))
          (hπ.2.1 (A.b.wt.v k) (A.b.wt.i k))
        simp only [pushCh, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe] at this
        change algebraMap B (Spo A) (A.b.lam (MvPowerSeries.constantCoeff
          (MvPowerSeries.C (MvPowerSeries.X (Sum.inr k))))) = _
        rw [MvPowerSeries.constantCoeff_C, A.b.segmentWeightExponent, map_sub, map_mul, map_one,
          ← IsScalarTower.algebraMap_apply]
        erw [this]
    · intro p
      rw [hsy]
      refine Eq.trans ?_ (hπ.2.2.2.2 p.1 p.2).symm
      simp [rm_cc, MvPowerSeries.constantCoeff_X]
end UpperTheory.V.Pa.Core
