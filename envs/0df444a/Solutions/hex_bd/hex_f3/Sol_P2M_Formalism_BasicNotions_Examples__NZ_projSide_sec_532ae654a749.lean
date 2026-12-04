-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_projSide_sec_532ae654a749
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:11:21.830625+00:00
-- url     : https://prove2.me/submissions/afbc69e7-af0d-4d09-a632-2c0c4a848525

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
import Theorems.hex_f3.hex_f5.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_iota_fd9fdedd59c4
import Theorems.hex_ba.hex_2a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projectionSide_mem_iff_ae4adda98c82
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5f.hex_f2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eP_secB_d2cb118aae14
import Theorems.hex_be.hex_d2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_c37c45d21e46
import Theorems.hex_0c.hex_8c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_of_ker_87de5c3f551c
import Theorems.hex_92.hex_1c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prB_secB_57acea923a6e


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
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) : (∀ y, (PS).iota μ (secB b a y) = y) ∧ (∀ y, secB b a y ∈ (PS).V0 μ) ∧
    (∀ y, ∀ u ∈ (PS).Usp μ, inner ℂ u (secB b a y) = 0) ∧
    ∀ y z, inner ℂ (secB b a y) (secB b a z) = inner ℂ y z := by
  refine ⟨fun y => ?_, fun y => (projectionSide_mem_iff D c χ0 h0 hm b a n1 hn h1 μ _).mpr (eP_secB b a n1 hn y),
    fun y u hu => ?_, inner_secB b a (hn.trans h1)⟩
  · rw [projSide_iota]; exact prB_secB b a _ y
  · have h2 : (PS).iota μ u = 0 := hu.2
    rw [projSide_iota] at h2
    exact inner_secB_of_ker b a _ h2 y
end Formalism.BasicNotions.Examples₂.NZ
