-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.Determ.eq_one_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:30:17.803134+00:00
-- url     : https://prove2.me/submissions/df47bc16-c957-44ff-8732-3bc81de9aae9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Theorems.hex_ff.hex_ec.Thm_GlobalTheory_Mem_Chr_Determ_exists_prod_inf_mul_finPart
import Theorems.hex_c5.hex_d8.Thm_GlobalTheory_Mem_Chr_Determ_loc_eq_one
import Theorems.hex_79.hex_33.Thm_GlobalTheory_Mem_Chr_Determ_inf_eq_one
import Theorems.hex_70.hex_9f.Thm_GlobalTheory_Mem_Chr_exists_prod_unif_mul_unitIdl
import Theorems.hex_94.hex_f6.Thm_GlobalTheory_Mem_Chr_finPartI_mem_unitIdl
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_Mem_LocTriv_eq_one_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.Determ
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.Chr.Determ
theorem _root_.solution {ψ : Ideles L →* ℂˣ} (hψ : Continuous ψ)
    (hf : ∀ v k, ψ (localIdele L v (atFin v k)) = 1) (hi : ∀ k, ψ (infDiag k) = 1) (a : Ideles L) : ψ a = 1 := by
  obtain ⟨S, n, u, hu, rfl, -⟩ := exists_prod_unif_mul_unitIdl L a
  obtain ⟨y, hy⟩ := exists_prod_inf_mul_finPart u
  have h1 : ψ (finPartI L u) = 1 :=
    GlobalTheory.Mem.LocTriv.eq_one_of_local L ψ hψ _ (finPartI_mem_unitIdl.2 hu) (fun _ => rfl) fun v x _ => loc_eq_one hψ v (hf v) x
  rw [← hy, map_mul, map_mul, h1, inf_eq_one hψ hi, map_prod, mul_one, mul_one]
  exact Finset.prod_eq_one fun v _ => by rw [map_zpow, hf, one_zpow]
end GlobalTheory.Mem.Chr.Determ
