-- Prove2me | solution 1 for Formalism.L2.Col.rll_put_mem_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:57:00.194162+00:00
-- url     : https://prove2.me/submissions/0c655af3-8aae-4d14-ab39-083c0587058d

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_62.hex_83.Thm_Formalism_L2_Col_rll_mem_St_iff
import Theorems.hex_af.hex_41.Thm_Formalism_L2_Col_rll_locL_std
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_37.hex_f4.Thm_Formalism_UG_P_afsplitC_int
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe
import Theorems.hex_bd.hex_ff.Thm_Formalism_UG_P_afsplitU_inv_coe
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem
import Theorems.hex_c1.hex_0f.Thm_Formalism_UG_P_afsplit_stab_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {g : GL (Fin n) (E ⊗[F] v.adicCompletion F)}
    (hg : g ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n))) :
    rll_put n v g ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
  rw [rll_locL_std] at hg
  obtain ⟨h1, h2⟩ := (afsplit_stab_iff _ g).1 hg
  rw [rll_mem_St_iff]
  constructor
  · intro i j
    rw [rll_put, afsplitU_coe]
    exact afsplitC_int v _ _ h1 (fun i j => by rw [Units.val_one]; exact afsplit_one_mem _ i j) i j
  · intro i j
    rw [rll_put, afsplitU_inv_coe]
    exact afsplitC_int v _ _ h2 (fun i j => by rw [inv_one, Units.val_one]; exact afsplit_one_mem _ i j) i j
end Formalism.L2.Col
