-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitCoef.exists_natCast_dvd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:19:44.522842+00:00
-- url     : https://prove2.me/submissions/2b65bd87-c75a-4cfe-bb13-f3d18318a40c

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameAdjointChartBijectiveConjugateHalfStatement
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_1e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatConjHalfLocallyConstantCompactSupp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitCoef
variable {D : D7}
namespace GlobalTheory.DownLift.SplitCoef
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) {ϖ : GlobalTheory.SplitHecke.Ov D v} (hϖ : Irreducible ϖ)
    (m : ℕ) (hm : 0 < m) : ∃ N : ℕ, (m : GlobalTheory.SplitHecke.Ov D v) ∣ ϖ ^ N := by
  have hne : (m : GlobalTheory.SplitHecke.Ov D v) ≠ 0 := by
    intro h
    have h1 := congrArg (algebraMap (GlobalTheory.SplitHecke.Ov D v) (Fv D.host.F v)) h
    rw [map_natCast, map_zero, ← map_natCast (algebraMap D.host.F (Fv D.host.F v))] at h1
    have h2 := (algebraMap D.host.F (Fv D.host.F v)).injective (h1.trans (map_zero _).symm)
    exact hm.ne' (by exact_mod_cast h2)
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hϖ
  exact ⟨N, (u : GlobalTheory.SplitHecke.Ov D v), hu.symm⟩
end GlobalTheory.DownLift.SplitCoef
