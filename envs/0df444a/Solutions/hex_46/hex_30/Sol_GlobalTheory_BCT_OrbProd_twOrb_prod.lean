-- Prove2me | solution 1 for GlobalTheory.BCT.OrbProd.twOrb_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:50:45.529505+00:00
-- url     : https://prove2.me/submissions/f8b8accc-fbdf-478a-a7a2-831346188471

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_BCT_OrbProd_twCent_prod
import Theorems.hex_43.hex_d1.Thm_GlobalTheory_BCT_OrbProd_twOrb_eq
import Theorems.hex_8f.hex_a6.Thm_GlobalTheory_BCT_OrbProd_orbTerm_inv
import Theorems.hex_13.hex_3d.Thm_GlobalTheory_BCT_OrbProd_orbTerm_prod
import Theorems.hex_48.hex_50.Thm_GlobalTheory_BCT_OrbProd_dcPair_bij
import Theorems.hex_19.hex_62.Thm_GlobalTheory_BCT_OrbProd_finsum_prod_mul_of_finite
import Theorems.hex_e8.hex_49.Thm_GlobalTheory_BCT_OrbProd_support_sub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbProd
namespace GlobalTheory.BCT.OrbProd
theorem _root_.solution : ∀ (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G'] (θ : G →* G) (θ' : G' →* G') (K : Subgroup G) (K' : Subgroup G') (δ : G) (δ' : G') (f : G → ℂ) (f' : G' → ℂ), (∀ x : G, (rStab fun k : K => f ((x * k)⁻¹ * δ * θ (x * k))).index ≠ 0) → (∀ x : G', (rStab fun k : K' => f' ((x * k)⁻¹ * δ' * θ' (x * k))).index ≠ 0) → {q : DoubleCoset.Quotient (twCent θ δ : Set G) (K : Set G) | ∃ k ∈ K, f ((Quotient.out q * k)⁻¹ * δ * θ (Quotient.out q * k)) ≠ 0}.Finite → {q : DoubleCoset.Quotient (twCent θ' δ' : Set G') (K' : Set G') | ∃ k ∈ K', f' ((Quotient.out q * k)⁻¹ * δ' * θ' (Quotient.out q * k)) ≠ 0}.Finite → twOrb (θ.prodMap θ') (K.prod K') (δ, δ') (fun y => f y.1 * f' y.2) = twOrb θ K δ f * twOrb θ' K' δ' f' := by
  intro G G' _ _ _ _ _ _ _ _ θ θ' K K' δ δ' f f' hf hf' hfin hfin'
  rw [twOrb_eq, twOrb_eq, twOrb_eq, twCent_prod,
    ← finsum_comp_equiv (Equiv.ofBijective _ (dcPair_bij (twCent θ δ) K (twCent θ' δ') K'))]
  have hz : ∀ z, orbTerm (θ.prodMap θ') (K.prod K') (δ, δ') (fun y => f y.1 * f' y.2)
      (Quotient.out (Equiv.ofBijective _ (dcPair_bij (twCent θ δ) K (twCent θ' δ') K') z)) =
      orbTerm θ K δ f (Quotient.out z.1) * orbTerm θ' K' δ' f' (Quotient.out z.2) := by
    intro z
    obtain ⟨a, b, ha, hb, e⟩ := DoubleCoset.mk_out_eq_mul ((twCent θ δ).prod (twCent θ' δ')) (K.prod K')
      (Quotient.out z.1, Quotient.out z.2)
    rw [Subgroup.mem_prod] at ha hb
    have e2 : Quotient.out (Equiv.ofBijective _ (dcPair_bij (twCent θ δ) K (twCent θ' δ') K') z) =
        (a.1 * Quotient.out z.1 * b.1, a.2 * Quotient.out z.2 * b.2) := e
    rw [e2, orbTerm_prod θ θ' K K' δ δ' f f' _ _ (hf _) (hf' _), orbTerm_inv θ K δ f hf ha.1 hb.1,
      orbTerm_inv θ' K' δ' f' hf' ha.2 hb.2]
  rw [finsum_congr hz]
  exact finsum_prod_mul_of_finite _ _ (hfin.subset (support_sub θ K δ f))
    (hfin'.subset (support_sub θ' K' δ' f'))
end GlobalTheory.BCT.OrbProd
