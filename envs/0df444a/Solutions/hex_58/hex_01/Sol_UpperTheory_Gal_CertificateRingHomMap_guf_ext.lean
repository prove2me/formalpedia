-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.guf_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:34:00.57802+00:00
-- url     : https://prove2.me/submissions/2ca322e7-5e97-4d3e-b747-130d7472f48b

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_80.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_InvTMemSim
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.LFun (KGL IsSatVecGL heckeVec satEig)
open GlobalTheory.CongL (SatU)
open GlobalTheory.Cong (Apart)
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace UpperTheory.Gal.CertificateRingHomMap
theorem _root_.solution {g g' : GUf E n} (h1 : sim g = sim g') (h2 : ∀ w, comp w g = comp w g') : g = g' :=
  Subtype.ext (Prod.ext (Units.ext (GlobalTheory.SplitPts.matAf_ext fun w => congrArg Units.val (h2 w))) h1)
end UpperTheory.Gal.CertificateRingHomMap
