-- Prove2me | solution 1 for GlobalTheory.ConsWhole.consWSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:22:01.75648+00:00
-- url     : https://prove2.me/submissions/b1dab89d-b083-4935-8ea0-06ca420c14f4

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_bc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutes
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernModelRootConsistent
import Definitions.hex_ae.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantChainOfHyp
import Theorems.hex_6d.hex_da.Thm_GlobalTheory_ConsWhole_consW_of
import Theorems.hex_08.hex_61.Thm_GlobalTheory_ShFam_Pad_LieGen_lieW_gen
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_77.hex_67.Thm_GlobalTheory_VertCommAdm_comm_mdlOf
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.HodgeTateGlobal
open GlobalTheory GlobalTheory.ConsWhole
variable {D : D7} {p : ℕ} [Fact p.Prime] {N : ℕ} {rk : Emb D p → ℕ} (M : DV.Mdl D p N rk)
  (rt : Bool × Rt D.what₂.Tau N → M.Z.LB)
namespace GlobalTheory.ConsWhole
theorem _root_.solution (hC : AtAll fun _ O _ _ _ _ jc z => Cons (mdlOf z jc) (rootOf z jc) O.Y.chern) : ConsWSt := by
  intro D O hO p _ W hW jc hP z
  exact consW_of (mdlOf z jc) (rootOf z jc) O.Y.j O.Y.chern
    (GlobalTheory.VertCommAdm.comm_mdlOf D O.A O.N O.j O.S O.κ p Fact.out W hW z jc)
    (GlobalTheory.ShFam.Pad.LieGen.lieW_gen D O.A O.N O.j O.S O.κ p Fact.out W hW z jc) (hC D O hO p W hW jc hP z)
end GlobalTheory.ConsWhole
