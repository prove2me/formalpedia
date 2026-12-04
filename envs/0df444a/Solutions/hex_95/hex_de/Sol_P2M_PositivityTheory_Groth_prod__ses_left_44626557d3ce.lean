-- Prove2me | solution 1 for P2M_PositivityTheory_Groth_prod__ses_left_44626557d3ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:50.948277+00:00
-- url     : https://prove2.me/submissions/7ed65fd6-300b-4baa-bf84-efb2bb15a89d

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_d7.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_c1.hex_f0.Thm_PositivityTheory_Groth_continuous_levi_pair
import Theorems.hex_4b.hex_a8.Thm_PositivityTheory_Groth_parInd_ses
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace PositivityTheory.Groth
theorem _root_.solution {A B C W : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup W] [Module ℂ W]
    {α : Representation ℂ (GL (Fin r) k) A} {β : Representation ℂ (GL (Fin r) k) B}
    {γ : Representation ℂ (GL (Fin r) k) C} (ρ : Representation ℂ (GL (Fin t) k) W)
    (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ) (hi : Function.Injective i)
    (hq : Function.Surjective q) (he : Function.Exact i q) (hβ : IsSmooth β) (hρ : IsSmooth ρ) :
    ∃ (I : (prod₂ α ρ).IntertwiningMap (prod₂ β ρ)) (Q : (prod₂ β ρ).IntertwiningMap (prod₂ γ ρ)),
      Function.Injective I ∧ Function.Surjective Q ∧ Function.Exact I Q := by
  let s := (leviTwo k (Fin r) (Fin t)).symm.toMonoidHom
  have hi' : Function.Injective (compMap (extL i ρ) s) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hi
  have hq' : Function.Surjective (compMap (extL q ρ) s) := LinearMap.rTensor_surjective W hq
  have he' : Function.Exact (compMap (extL i ρ) s) (compMap (extL q ρ) s) :=
    rTensor_exact W (f := i.toLinearMap) (g := q.toLinearMap) he hq
  obtain ⟨h1, h2, h3⟩ := parInd_ses (two (stdSum (rfl : r + t = r + t))) _ _ hi' hq' he'
    (isSmooth_comp (isSmooth_extTensor hβ hρ) _ continuous_levi_pair)
  exact ⟨_, _, h1, h2, h3⟩
end PositivityTheory.Groth
