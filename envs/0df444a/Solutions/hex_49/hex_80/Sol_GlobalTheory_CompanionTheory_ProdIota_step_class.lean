-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ProdIota.step_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:18:00.106711+00:00
-- url     : https://prove2.me/submissions/078c7dbd-e476-4529-95ee-df83c831c386

import Mathlib
import Definitions.hex_71.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_ProdIotaRev
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquiv
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductReverseContragredientHolds
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdIota
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ProdIota
theorem _root_.solution {N h : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin N) k) V}
    (d : Fin h → ℕ) (hd : ∑ a, d a = N) {Y : Fin h → Type} [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (Y a)) (hs : ∀ a, IsSmooth (σ a)) (hi : ∀ a, (σ a).IsIrreducible)
    (A : Nonempty (ρ.Equiv (multiProd (stdBlocks d hd) σ))) :
    Nonempty (ρ.Equiv (prodIrr (fun a => IrrGL.of (σ a) (hs a) (hi a)) hd)) :=
  A.map fun A => A.trans (prodIrrEquiv hd σ hs hi)
end GlobalTheory.CompanionTheory.ProdIota
