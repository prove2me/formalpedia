-- Prove2me | solution 1 for Formalism.L2.Col.reducedMatrix_parahoric_corner_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:21.790493+00:00
-- url     : https://prove2.me/submissions/cb8252a8-6d4d-4c45-a958-9140b891da73

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_54.hex_96.Thm_Formalism_L2_Col_framePos_lt
import Theorems.hex_9e.hex_4a.Thm_Formalism_L2_Col_reducedMatrix_eq_reduction_frameEntry
import Theorems.hex_81.hex_f4.Thm_Formalism_L2_Col_JGsym_red
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hκ : κ ∈ LocE.JGsym P q k₀ rS r t n c)
    (l l' : Fin (n + c)) (hl : LocE.fPos k₀ c n l.1 < k₀) (hl' : LocE.fPos k₀ c n l'.1 = k₀ + rS) : ob2M P q κ l l' = 0 := by
  have hq0 := ciQ_ne_zero hu
  have hlt' := framePos_lt hk l'.2
  rw [hl'] at hlt'
  rw [reducedMatrix_eq_reduction_frameEntry hk, hl']
  exact JGsym_red hq hq0 hk hr.le hκ (framePos_lt hk l.2) (by omega) hlt' (by omega) (Or.inr ⟨rfl, hl⟩)
end Formalism.L2.Col
