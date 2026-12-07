-- Prove2me | solution 1 for GlobalTheory.PointGroup.exists_selfDual_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:33:35.221509+00:00
-- url     : https://prove2.me/submissions/1119db23-bdd4-4603-8500-99a4b68f852d

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_07.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPointStatement
import Definitions.hex_99.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwichStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichLatticeRep
import Theorems.hex_c3.hex_65.Thm_GlobalTheory_PointGroup_exists_group
import Theorems.hex_07.hex_27.Thm_GlobalTheory_PointGroup_exists_action_point
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_PointGroup_exists_pol_point
import Theorems.hex_a8.hex_c1.Thm_GlobalTheory_PointGroup_exists_lie_point
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_PDivGroup_dlog_tateMap
import Theorems.hex_88.hex_28.Thm_GlobalTheory_PDivGroup_pairing_flip_bijective
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_PDivGroup_pairing_tateMap
import Theorems.hex_29.hex_c4.Thm_GlobalTheory_PointGroup_isIntegrallyClosedIn_of_integers
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_93.hex_57.Thm_GlobalTheory_T_exists_pdiv_group_for_point
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.PointGroup
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Algebra ℤ_[p] O]
  [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
  (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.PointGroup
theorem _root_.solution : GlobalTheory.Published.ScholzeWeinsteinB → ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] [IsDomain O] (ε : PreTilt O p) (hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε), GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.HodgeTateSandwichAt hε → ∀ (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.KernelShape P → ∃ (G : PDivGroup p O) (e : G.Tate ≃ₗ[ℤ_[p]] P.T) (ρ : Action (ℤ_[p] ⊗[ℤ] Λ) G) (pol : G ≅ G.dual) (l : ReciprocityTheory.ChartRestriction.G.Pdiv.LieG P.Gt ≃ G.Lie) (ζ : (PDivGroup.mu p O).Tate), Function.Bijective (fun a : ℤ_[p] => a • ζ) ∧ (∀ s t, pairing G O s (tateMap G G.dual O pol.hom t) = pairT P.A P.eps (e s) (e t) • ζ) ∧ (∀ x t, l x (dlog (G := G) (tateMap G G.dual O pol.hom t)) = (P.al₀ (e t)).1 x) ∧ ∀ (a : Λ) t, e (ρ.onTate O (1 ⊗ₜ a) t) = P.actT a (e t) := by
  intro SW p _ C _ _ _ v O _ _ _ _ _ _ _ _ ε hε H Λ _ _ P K
  obtain ⟨G₁, e₁, l₁, c, ζ, hζ, hc, hl⟩ := GlobalTheory.T.exists_pdiv_group_for_point p C v O Λ P
  obtain ⟨G, e, hG⟩ := exists_group P SW
  obtain ⟨ρ, hρ⟩ := exists_action_point P e SW K hG
  obtain ⟨pol, hpol⟩ := exists_pol_point P e SW K hG H hζ
  obtain ⟨i, hi, hi'⟩ := exists_lie_point P e SW K hG H hζ e₁ l₁ c hc hl
  refine ⟨G, e, ρ, pol, l₁.trans (Equiv.ofBijective _ hi'), ζ, hζ, hpol, fun x t => ?_, hρ⟩
  have := isIntegrallyClosedIn_of_integers P.integers
  have h1 : tateMap _ _ O (dualHom G₁ G i) (tateMap G G.dual O pol.hom t) = c (e t) :=
    (G₁.pairing_flip_bijective C).1 (LinearMap.ext fun s => by
      rw [LinearMap.flip_apply, LinearMap.flip_apply, ← pairing_tateMap, hpol, hi, hc])
  rw [Equiv.trans_apply, Equiv.ofBijective_apply, lieMap_apply, ← dlog_tateMap, h1, hl]
end GlobalTheory.PointGroup
