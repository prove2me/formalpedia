-- Prove2me | solution 1 for Formalism.L2.Col.rlt_isClosed_UAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:51:39.119011+00:00
-- url     : https://prove2.me/submissions/03a51976-b471-4b78-873a-94ea6f35f6b6

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_91.hex_8c.Thm_Formalism_L2_Col_rlt_continuous_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
attribute [local instance] rlt_top rlt_topRing adeles_t2Space
namespace Formalism.L2.Col
theorem _root_.solution : IsClosed (UAd hc n : Set (GL (Fin n) 𝒜)) := by
  have hσ := rlt_continuous_sig (F := F) (E := E) hc.sig
  have h1 : Continuous fun u : GL (Fin n) 𝒜 =>
      Formalism.UG.cT (Formalism.UG.sigR hc.sig (FiniteAdeleRing (𝓞 F) F)) (u : Matrix (Fin n) (Fin n) 𝒜) *
      ((1 : Matrix (Fin n) (Fin n) E).map (Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F))) * (u : Matrix (Fin n) (Fin n) 𝒜) := by
    unfold Formalism.UG.cT
    exact (((Units.continuous_val.matrix_map hσ).matrix_transpose).matrix_mul continuous_const).matrix_mul Units.continuous_val
  exact isClosed_eq h1 continuous_const
end Formalism.L2.Col
