-- Prove2me | solution 1 for GlobalTheory.Ker.LevCong.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:00:30.027883+00:00
-- url     : https://prove2.me/submissions/2096fb9f-6a1e-4abd-aa6d-2332c455b68c

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevCong
variable {D : D7}
namespace GlobalTheory.Ker.LevCong
theorem _root_.solution (I : Ideal (𝓞 D.host.F)) (hI : I ≠ ⊥) : ∃ α ∈ intAf D.host.F,
    (∀ v : HeightOneSpectrum (𝓞 D.host.F), I ≤ v.asIdeal → evalV D.host.F v α = 1) ∧
    ∀ (V : HSp D) (J : Ideal (𝓞 D.host.F)) (g : GA D V), J ≤ I → TrivAt V J g →
      (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) : Formalism.L2.Theta.AE D) • mt V g =
        (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) : Formalism.L2.Theta.AE D) • 1 := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 D.host.F) | I ≤ v.asIdeal}.Finite :=
    (Ideal.finite_factors hI).subset fun v hv => Ideal.dvd_iff_le.mpr hv
  have hev : ∀ w, evalV D.host.F w (∑ v ∈ hfin.toFinset, singleV D.host.F v 1) =
      if w ∈ hfin.toFinset then 1 else 0 := by
    intro w
    rw [map_sum]
    rw [Finset.sum_congr rfl (g := fun v => if w = v then (1 : Fv D.host.F w) else 0)]
    · exact Finset.sum_ite_eq _ _ _
    · intro v _
      by_cases h : w = v
      · subst h; rw [GlobalTheory.LatVac.evalV_singleV_same, if_pos rfl]
      · rw [GlobalTheory.LatVac.evalV_singleV_ne _ _ _ h, if_neg h]
  refine ⟨∑ v ∈ hfin.toFinset, singleV D.host.F v 1, ?_, ?_, ?_⟩
  · intro w
    rw [hev w]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro v hv
    rw [hev v, if_pos (hfin.mem_toFinset.mpr hv)]
  · intro V J g hJ hg
    have he : (pairA D.host.F 0 (∑ v ∈ hfin.toFinset, singleV D.host.F v 1) ⊗ₜ[D.host.F] (1 : D.host.E) : AE D) =
        ∑ v ∈ hfin.toFinset, algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (singleV D.host.F v 1)) := by
      show _ = ∑ v ∈ hfin.toFinset, (pairA D.host.F 0 (singleV D.host.F v 1)) ⊗ₜ[D.host.F] (1 : D.host.E)
      rw [← TensorProduct.sum_tmul]
      congr 1
      exact map_sum (HatLat.finL D.host.F) (fun v => singleV D.host.F v 1) hfin.toFinset
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← mul_sub,
      ← Matrix.sub_apply, he, Finset.sum_mul]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hvI : I ≤ v.asIdeal := hfin.mem_toFinset.mp hv
    exact hg v (hJ.trans hvI) _ ⟨singleV D.host.F v 1, rfl, GlobalTheory.LatVac.evalV_singleV_same _ v,
      fun v' h => GlobalTheory.LatVac.evalV_singleV_ne _ v v' h⟩ i j
end GlobalTheory.Ker.LevCong
