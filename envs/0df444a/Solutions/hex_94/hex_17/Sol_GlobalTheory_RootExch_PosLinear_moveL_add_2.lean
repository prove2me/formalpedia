-- Prove2me | solution 2 for GlobalTheory.RootExch.PosLinear.moveL_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:03.521362+00:00
-- url     : https://prove2.me/submissions/52d587c6-deac-438d-89e0-9af8fbd0d80c

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_b6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffIntegrableContinuous
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchange
import Definitions.hex_e9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentityStatement
import Definitions.hex_21.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_ae.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinear
import Theorems.hex_4b.hex_46.Thm_GlobalTheory_RootExch_PosLinear_exL_add
import Theorems.hex_b0.hex_d9.Thm_GlobalTheory_RootExch_PosLinear_lvl_moveL
import Theorems.hex_4f.hex_21.Thm_GlobalTheory_RootExch_PosLinear_eqv_moveL
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.RootExch.PosLinear
theorem _root_.solution (P : PosDatum A B ι) {ψ} (hψ : IsStdChar D ψ (-1)) {β β' : GA D B → ℂ} (h1 : Lvl β)
    (h2 : ∀ ε, Eqv P.bes ψ ε β) (h1' : Lvl β') (h2' : ∀ ε, Eqv P.bes ψ ε β') (l : List (Fin P.n)) (hl : l.Nodup) :
    moveL P l (β + β') = moveL P l β + moveL P l β' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show toPosF P.bes (P.ε a) (P.m a) (P.p a) (moveL P l (β + β')) =
      toPosF P.bes (P.ε a) (P.m a) (P.p a) (moveL P l β) + toPosF P.bes (P.ε a) (P.m a) (P.p a) (moveL P l β')
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have hap : ∀ b ∈ l, (P.ε a + cA D (P.ε a)) * (P.ε b + cA D (P.ε b)) = 0 := fun b hb =>
      P.apart a b fun e => ha (e ▸ hb)
    rw [ih hl']
    refine exL_add P.bes hψ (P.split a) (P.m a) (P.haar a) (lvl_moveL P l h1) (eqv_moveL P ψ l hap (h2 _))
      (lvl_moveL P l h1') (eqv_moveL P ψ l hap (h2' _)) _ (fun j hj => ?_) ((List.pairwise_lt_finRange _).filter _)
    exact (P.one_le a).trans (of_decide_eq_true (List.mem_filter.1 hj).2)
end GlobalTheory.RootExch.PosLinear
