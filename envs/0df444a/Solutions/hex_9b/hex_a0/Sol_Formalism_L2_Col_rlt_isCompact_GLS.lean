-- Prove2me | solution 1 for Formalism.L2.Col.rlt_isCompact_GLS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:00.627064+00:00
-- url     : https://prove2.me/submissions/ef66cc47-064c-4a15-a1a9-f0a682ab781e

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_c3.hex_cd.Thm_Formalism_L2_Col_rlt_isCompact_MS
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
theorem _root_.solution : IsCompact {u : GL (Fin n) 𝒜 | (∀ i j, (u : Matrix (Fin n) (Fin n) 𝒜) i j ∈ Formalism.L2.Herm.intAf F E) ∧
    ∀ i j, ((u⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) i j ∈ Formalism.L2.Herm.intAf F E} := by
  have hK : IsCompact ({A : Matrix (Fin n) (Fin n) 𝒜 | ∀ i j, A i j ∈ Formalism.L2.Herm.intAf F E} ×ˢ
      (MulOpposite.opHomeomorph.symm ⁻¹' {A : Matrix (Fin n) (Fin n) 𝒜 | ∀ i j, A i j ∈ Formalism.L2.Herm.intAf F E})) :=
    (rlt_isCompact_MS n).prod ((Homeomorph.isCompact_preimage _).2 (rlt_isCompact_MS n))
  exact (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin n) (Fin n) 𝒜)).isCompact_preimage hK
end Formalism.L2.Col
