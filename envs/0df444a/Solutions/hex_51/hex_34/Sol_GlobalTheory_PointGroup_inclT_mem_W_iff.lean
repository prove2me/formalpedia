-- Prove2me | solution 1 for GlobalTheory.PointGroup.inclT_mem_W_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:10:47.160024+00:00
-- url     : https://prove2.me/submissions/81182675-44fe-4b94-8af6-fb7c0d803766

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
import Theorems.hex_f0.hex_5c.Thm_GlobalTheory_PointGroup_pairV_inclT
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_c8.hex_68.Thm_GlobalTheory_HTLat_Point_exists_smul_mem_latT
import Theorems.hex_7a.hex_c8.Thm_GlobalTheory_HTLat_Point_pairV_swap
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
theorem _root_.solution (K : GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.KernelShape P) (z : O ⊗[ℤ_[p]] P.T) :
    P.inclT z ∈ P.W ↔ ∀ x, P.inclT x ∈ P.W →
      LinearMap.BilinForm.baseChange O (pairT P.A P.eps) x z = 0 := by
  have h5 := K.2.2.2.2.1
  refine ⟨fun hz x hx => P.integers.hom_inj ?_, fun h => (h5 _).2 fun y hy => ?_⟩
  · rw [← pairV_inclT, map_zero]
    exact (h5 _).1 hx _ hz
  · obtain ⟨a, ha, x, hx⟩ := P.exists_smul_mem_latT y
    have h1 := pairV_inclT P x z
    rw [h x (by rw [hx, ← algebraMap_smul C a]; exact P.W.smul_mem _ hy), map_zero, hx,
      ← algebraMap_smul C a, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [P.pairV_swap, (mul_eq_zero.1 h1).resolve_left ((map_ne_zero_iff _ P.integers.hom_inj).2 ha),
      neg_zero]
end GlobalTheory.PointGroup
