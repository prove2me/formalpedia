-- Prove2me | solution 1 for UpperTheory.GalS.goodR_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:13:25.853202+00:00
-- url     : https://prove2.me/submissions/f5be4632-6b2a-465f-aa84-de09d446810b

import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Definitions.hex_2e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepTwist
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepWeilJumps
import Definitions.hex_34.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepMultisetJumps
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_6b.hex_6a.Thm_UpperTheory_GalS_nc_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.GalIsoBC GlobalTheory.HalfTwist
open UpperTheory UpperTheory.GalS
open UpperTheory.GalN (RelA)
namespace UpperTheory.GalS
theorem _root_.solution {D : D7} (h2 : AutomorphicGaloisAdmissible D.nd D.naut) (i : D.nd.Loc) {a : ℕ} (ha : 1 ≤ a) (π : D.naut.CG a)
    (hc : D.naut.csd π) (hr : D.naut.ralg π) :
    GoodR' D i a (fun w => D.naut.lpTw (D.naut.locG π w) ((1 - (a : ℝ)) / 2))
      (fun τ => (D.naut.infG π τ).map (fun z => -z + ((a : ℂ) - 1) / 2)) := by
  obtain ⟨ρ, c, s, o, u, -⟩ := (h2 i).1 a ha π hc hr
  refine ⟨ρ, c, s, o, fun w hw hn => ?_⟩
  obtain ⟨d, j, r⟩ := u w hw (Or.inr ((nc_tw _ _).1 hn))
  exact ⟨d, r.rel, fun τ hτ => by rw [j τ hτ, D.naut.jumpsInf_def i π τ hr]⟩
end UpperTheory.GalS
