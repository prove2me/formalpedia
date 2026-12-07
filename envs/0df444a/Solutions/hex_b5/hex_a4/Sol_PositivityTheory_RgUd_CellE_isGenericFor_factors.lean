-- Prove2me | solution 1 for PositivityTheory.RgUd.CellE.isGenericFor_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:37:02.564133+00:00
-- url     : https://prove2.me/submissions/d8463c44-3533-44fa-9135-5a48019cf266

import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_4b.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_PiTensorNontriviality_ExpLow
import Theorems.hex_4c.hex_c2.Thm_PositivityTheory_RgUd_CellE_nontrivial_of_piTensor
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_a0.hex_02.Thm_GlobalTheory_GenericUnitary_IsComplementaryProduct_of_equiv
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_LocGL_IsGenericFor_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_49.hex_f5.Thm_GlobalTheory_T_whittaker_heredity
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_b4.hex_d0.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_multiProd_9338b2387cd0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GroundTheory.Automorphic.Whittaker
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellE
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellE
theorem _root_.solution {r m : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Representation ℂ (GL (Fin r) k) V) (x : Representation ℂ (GL (Fin m) k) W) (hA : IsSmooth A)
    (hx : IsSmooth x) (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (h : IsGenericFor ψ (prod₂ A x)) :
    IsGenericFor ψ A ∧ IsGenericFor ψ x := by
  let P : Fin 2 → Σ n, GRep k n := ![⟨r, ⟨V, A⟩⟩, ⟨m, ⟨W, x⟩⟩]
  let d : Fin 2 → ℕ := fun a => (P a).1
  let π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (P a).2.V := fun a => (P a).2.ρ
  have hs : ∀ a, IsSmooth (π a) := by
    intro a
    fin_cases a
    exacts [hA, hx]
  obtain ⟨E⟩ := nonempty_prod₂_equiv_multiProd (Fin.sum_univ_two d) π
  have h' : IsGenericFor ψ (multiProd (stdBlocks d (Fin.sum_univ_two d)) π) :=
    IsGenericFor.of_equiv (π := prod₂ (π 0) (π 1)) h E
  obtain ⟨L⟩ := GlobalTheory.T.whittaker_heredity k ψ hc h1 2 _ d (Fin.sum_univ_two d) (fun a => (P a).2.V) π hs
  have hT : Nontrivial (⨂[ℂ] a, TwJacquet (π a) (unipB k (Fin (d a))) (whitChar ψ (d a))) := by
    have : Nontrivial (TwJacquet (multiProd (stdBlocks d (Fin.sum_univ_two d)) π) (unipB k (Fin (d 0 + d 1)))
      (whitChar ψ (d 0 + d 1))) := h'
    exact L.symm.toEquiv.nontrivial
  exact ⟨nontrivial_of_piTensor hT 0, nontrivial_of_piTensor hT 1⟩
end PositivityTheory.RgUd.CellE
