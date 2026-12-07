-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.boxSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:03.36032+00:00
-- url     : https://prove2.me/submissions/c89b54f1-1526-4b21-aba8-98272be5191c

import Mathlib
import Definitions.hex_df.hex_a6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinC
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxSec
import Theorems.hex_8f.hex_3c.Thm_GlobalTheory_ThK_Dbl_Box_isSec_of
import Theorems.hex_e0.hex_56.Thm_GlobalTheory_ThK_Dbl_Box_polData_kfin
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_ThK_Dbl_Box_box_kfin
import Theorems.hex_71.hex_82.Thm_GlobalTheory_ThK_Dbl_Dense_actsD_dop
import Theorems.hex_eb.hex_7e.Thm_P2M_GlobalTheory_ThK_Dbl_Dense_actsD_unique__f6607959fa3b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}
variable {A : Spc F E m} {Y : Spc F E n} {B : Base F E}
namespace GlobalTheory.ThK.Dbl.Box
namespace _root_.GlobalTheory.ThK.Dbl
theorem _root_.solution (hL : FinLevel) (hC : Stab2Cpt) : BoxSec := by
  intro F E _ _ _ _ _ σ B m n A Y M r s r' s' hB _ _ _ _ hY hM χ _ _ dd om S l hd h K a hK _ Φ₁ h1 Φ₂ h2
  refine isSec_of h (polData_kfin hM (fun g₁ s1 g₂ s2 f₁ p1 f₂ p2 => box_kfin hL hB hK (hC F E σ B n Y r' s' hB (.inr hY) K hK)
    h.weil.2.1.toIsSplitting hd (fun N n1 n2 => (sInf_le (a := N) ⟨fun f ⟨ε, hε⟩ => n1 ε f fun u u' hu hu' e => ?_,
      fun u hu f hf f₁ e => ?_⟩ : M.Pol B.ψ B.emb ≤ N)) s1 s2 p1 p2) h1 h2)
  · exact hε u u' hu hu' e _ _ (actsD_dop M hB.std hu f) (actsD_dop M hB.std hu' f)
  · rw [actsD_unique' M hB.std hu e]; exact n2 u hu f hf
end _root_.GlobalTheory.ThK.Dbl
end GlobalTheory.ThK.Dbl.Box
