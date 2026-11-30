-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Oasm.continuous_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:51:31.541971+00:00
-- url     : https://prove2.me/submissions/daa5ee98-c123-40b5-b70c-9b9c1f54e1f3

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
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
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Oasm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instT2k3
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCk3
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCM3
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.T.Nil.Orb.Oasm
theorem _root_.solution [IsTopologicalRing k] : Continuous (fun x : GL (Fin n) k × Sp k n => act x.1 x.2) := by
  have h1 : Continuous (fun x : GL (Fin n) k × Sp k n => (x.1 : Matrix (Fin n) (Fin n) k)) :=
    Units.continuous_val.comp continuous_fst
  have h2 : Continuous (fun x : GL (Fin n) k × Sp k n => ((x.1⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) :=
    Units.continuous_coe_inv.comp continuous_fst
  have h3 : Continuous (fun x : GL (Fin n) k × Sp k n => x.2.1) := continuous_fst.comp continuous_snd
  have h4 : Continuous (fun x : GL (Fin n) k × Sp k n => x.2.2) := continuous_snd.comp continuous_snd
  exact ((h1.matrix_mul h3).matrix_mul h2).prodMk (h1.matrix_mulVec h4)
end PositivityTheory.RgUd.T.Nil.Orb.Oasm
