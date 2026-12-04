-- Prove2me | solution 1 for Formalism.L2.Col.reduction_frameEntry_eq_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:40.639333+00:00
-- url     : https://prove2.me/submissions/6102086f-0623-4017-8d63-e2aeb002b844

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_42.hex_0a.Thm_Formalism_L2_Col_frameEntry_eq_scaled_coord
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_Col_symFIdx_lt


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
theorem _root_.solution {k₀ n c p p' : ℕ} (hk : k₀ ≤ n) (hp : p < n + c) (hp' : p' < n + c) (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap p p') =
      ob2M P q κ ⟨LocE.fIdx k₀ c n p, symFIdx_lt hk hp⟩ ⟨LocE.fIdx k₀ c n p', symFIdx_lt hk hp'⟩ := by
  rw [frameEntry_eq_scaled_coord hk hp hp']
  rfl
end Formalism.L2.Col
