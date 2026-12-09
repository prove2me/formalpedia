-- Prove2me | solution 1 for Formalism.L2.Col.mem_localLevel_of_mem_kOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:28.371864+00:00
-- url     : https://prove2.me/submissions/603a389a-44be-4827-a2af-b1f84ecbb09b

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Theorems.hex_10.hex_e9.Thm_Formalism_L2_Col_principal_le_congruence_subgroup
import Theorems.hex_b9.hex_d9.Thm_Formalism_L2_DIV_lc_stab_loc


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n]
variable {hc n}
variable (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {η : UAd hc n}
    (h1 : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1)
    (hK : (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ K1 hc n ST SG) : η ∈ mhlKv hc n v := by
  refine ⟨h1, ?_⟩
  have hS : (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :=
    congruence_subgroup_le_stabilizer hc n ST (principal_le_congruence_subgroup hc n ST SG hK)
  rw [St_one] at hS
  exact Formalism.L2.DIV.lc_stab_loc v (stdLat E n) _ hS
end Formalism.L2.Col
