-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_projSide_rrDef_444ece18be46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:11:19.289482+00:00
-- url     : https://prove2.me/submissions/69c81082-6b42-4268-b049-25d3ccec9dac

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
import Theorems.hex_f3.hex_f5.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_iota_fd9fdedd59c4
import Theorems.hex_ba.hex_2a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projectionSide_mem_iff_ae4adda98c82
import Theorems.hex_a2.hex_f1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_img_lemma_843f5170784c
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_8b.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__NZ_RRset_gen_eda4b2e44e16
import Theorems.hex_5f.hex_f2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eP_secB_d2cb118aae14
import Theorems.hex_5a.hex_88.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rrDef_of_244669549706


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)
variable (hO : OFull D)
include hO
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : (PS).RRDef := by
  refine rrDef_of _ (stdH D.what₂.LL n).L (fun w y => ?_) rfl
  rw [RRset_gen, projSide_iota]
  exact img_lemma b a D.what₂.embLL D.what₂.OtoLL hO (hn.trans h1) _
    (fun z => (projectionSide_mem_iff D c χ0 h0 hm b a n1 hn h1 _ _).mpr (eP_secB b a n1 hn z)) y
end Formalism.BasicNotions.Examples₂.NZ
