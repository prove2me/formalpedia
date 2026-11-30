-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.ofHCParam_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:39:27.727655+00:00
-- url     : https://prove2.me/submissions/de329fc3-688b-4499-ada2-fc9627b0dba2

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
variable {G}
variable (G)
variable {G}
variable (G)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {R : Ranks} (P : HCParam R) (s ga : ℕ) (cen : ℕ → ℤ) :
    (∀ i, P.v i = (ofHCParam P s ga cen).v (i.1 + 2)) ∧ (∀ l, P.b l = (ofHCParam P s ga cen).b (l.1 + 1)) ∧
      ∀ l, P.e l = (ofHCParam P s ga cen).e (l.1 + 1) :=
  ⟨fun i => (extend_cast 2 P.v_int i).symm, fun l => (extend_cast 1 P.b_int l).symm,
    fun l => (extend_cast 1 P.e_int l).symm⟩
end GlobalTheory.SignedHC.GridData
