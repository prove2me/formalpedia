-- Prove2me | solution 1 for GlobalTheory.AV.KerPart.exists_kerPow_primePow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:48:27.089841+00:00
-- url     : https://prove2.me/submissions/0eb12ecc-3816-405f-af92-4f77b0a2ec6c

import Mathlib
import Definitions.hex_af.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKerIdealDvd
import Definitions.hex_d3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTowerAndHeightEqTwoDim
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelPartMulOfCoprimeAbelianVarietyStatement
import Definitions.hex_87.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelPartOrderPrimeToP
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_35.hex_b1.Thm_GlobalTheory_AVTower_exists_tower
import Theorems.hex_7c.hex_f6.Thm_GlobalTheory_AV_KerPart_finrank_quot_kerIdeal_dvd
import Theorems.hex_50.hex_52.Thm_GlobalTheory_AV_KerPart_kerPow_kerPt
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_6b.hex_a1.Thm_GlobalTheory_RaynaudPDiv_exists_tower
import Theorems.hex_53.hex_44.Thm_GlobalTheory_SecTower_exists_tower
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c8.hex_45.Thm_GlobalTheory_SemiAbelianTower_exists_tower
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_92.hex_94.Thm_GlobalTheory_TateSeq_exists_tower
import Theorems.hex_a7.hex_76.Thm_GlobalTheory_TorsionMatrix_exists_tower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.MonObj
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.KerPart
namespace GlobalTheory.AV.KerPart
theorem _root_.solution {k : Type} [Field k] {A B : AbVar k} (f : A ⟶ B) (q e : ℕ) (hq : q.Prime) :
    ∃ (H : Type) (_ : CommRing H) (_ : Algebra k H) (i : ptOver k H ⟶ A.X),
      KerPow f (q ^ e) H i ∧ ∃ j : ℕ, Module.finrank k H = q ^ j := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨G, -, ⟨tA⟩⟩ := GlobalTheory.AVTower.exists_tower q k A
  obtain ⟨G', -, ⟨tB⟩⟩ := GlobalTheory.AVTower.exists_tower q k B
  refine ⟨_, inferInstance, inferInstance, kerPt tA tB f e, kerPow_kerPt tA tB f e, ?_⟩
  exact (Nat.dvd_prime_pow hq).1 (finrank_quot_kerIdeal_dvd (tA.map tB f.hom) e) |>.imp fun _ h => h.2
end GlobalTheory.AV.KerPart
