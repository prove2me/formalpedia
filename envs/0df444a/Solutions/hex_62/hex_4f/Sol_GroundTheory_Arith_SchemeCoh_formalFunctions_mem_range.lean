-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.formalFunctions_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:52:39.460569+00:00
-- url     : https://prove2.me/submissions/a91d5f6a-6d3a-4b8a-bab5-a4eee8525e3c

import Mathlib
import Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_57.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalTower
import Theorems.hex_80.hex_e8.Thm_P2M_GroundTheory_Arith_SchemeCoh_formal__comm_e599044a6921
import Theorems.hex_79.hex_5a.Thm_P2M_GroundTheory_Arith_SchemeCoh_formal__comm_0859835ad9da
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_be.hex_32.Thm_P2M_GroundTheory_Arith_SchemeCoh_formal__injective_1007d2d7a745
import Theorems.hex_c4.hex_70.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_formal__9ed3b71cbf2c
import Theorems.hex_b8.hex_f7.Thm_GroundTheory_Arith_SchemeCoh_exists_finite_affineCover
import Theorems.hex_05.hex_ea.Thm_GroundTheory_Arith_SchemeCoh_isSeparated_of_over
import Theorems.hex_f3.hex_18.Thm_P2M_GroundTheory_Arith_SchemeCoh_towerComp_formal_Q_val_a7507fbcbafc
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_08.hex_1a.Thm_GroundTheory_Arith_SchemeCoh_exists_transMap_eq_zero
import Theorems.hex_51.hex_e8.Thm_P2M_GroundTheory_Arith_SchemeCoh_H_map_f___5f0aedcbf060

/- Private copy of GroundTheory.Arith.SchemeCoh.exists_towerComp_formalτQ_eq_zero with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [IsProper (X ↘ Spec (.of A))] (hF : IsCoherent F)
include hF
namespace GroundTheory.Arith.SchemeCoh
private theorem _root_.GroundTheory.Arith.SchemeCoh.exists_towerComp_formalτQ_eq_zero (q : ℕ) :
    ∃ c, ∀ n, towerComp (E := fun m => formalQ I F q m) (formalτQ I F q) n c = 0 := by
  have := hF.1
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
  have := isSeparated_of_over (A := A) (X := X)
  obtain ⟨ι, _, 𝔘, hUtop, hU⟩ := exists_finite_affineCover X
  obtain ⟨c, hc⟩ := exists_transMap_eq_zero I hF 𝔘 hU (q + 1) hUtop
  refine ⟨c, fun n => LinearMap.ext fun y => Subtype.ext ?_⟩
  rw [towerComp_formalτQ_val, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  obtain ⟨x, hx⟩ := y.2
  obtain ⟨yČ, hyČ⟩ :=
    (cechHLinearEquivH 𝔘 hUtop hU A (idealPow I F (n + c + 1)) (q + 1)).surjective y.1
  have hι : cechHMap 𝔘 (modulesAbMap (idealPowι I F (n + c + 1))).hom (q + 1) yČ = 0 := by
    apply (cechHLinearEquivH 𝔘 hUtop hU A F (q + 1)).injective
    rw [map_zero]
    change cechHLinearEquivH 𝔘 hUtop hU A F (q + 1)
      (cechH.linearMap 𝔘 A (idealPowι I F (n + c + 1)) (q + 1) yČ) = 0
    rw [cechHLinearEquivH_naturality, hyČ, ← hx]
    exact H.map_f_δ (shortExact_abSC_quotPow I F (n + c)) rfl x
  rw [← hyČ, ← cechHLinearEquivH_naturality]
  change cechHLinearEquivH 𝔘 hUtop hU A (idealPow I F (n + 1)) (q + 1)
    (cechHMap 𝔘 (modulesAbMap (transMap I F n c)).hom (q + 1) yČ) = 0
  rw [hc n yČ hι, map_zero]
end GroundTheory.Arith.SchemeCoh
end
end

/- Private copy of GroundTheory.Arith.SchemeCoh.mem_range_formalβ_of_mem_towerLimit with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (F : X.Modules) (q : ℕ)
variable {I F q}
namespace GroundTheory.Arith.SchemeCoh
private theorem _root_.GroundTheory.Arith.SchemeCoh.mem_range_formalβ_of_mem_towerLimit {c : ℕ}
    (hQ : ∀ n, towerComp (E := fun m => formalQ I F q m) (formalτQ I F q) n c = 0)
    {x : ∀ n, Sheaf.H.{u} (modulesAb (quotPow I F n)) q} (hx : x ∈ towerLimit (E := fun m => Sheaf.H.{u} (modulesAb (quotPow I F m)) q) (formalτE I F q))
    (n : ℕ) : x n ∈ LinearMap.range (formalβ I F q n) := by
  obtain ⟨p, hp⟩ := (bijective_towerLimitMap (formalτP I F q) (formalτE I F q) (formalτQ I F q)
    (formalι I F q) (formalπ I F q) (formalι_comm I F q) (formalπ_comm I F q)
    (formalι_injective I F q) (range_formalι I F q) hQ).2 ⟨x, hx⟩
  obtain ⟨h, hh⟩ := Submodule.Quotient.mk_surjective _ (p.1 n)
  refine ⟨h, ?_⟩
  have := congrArg (fun y => y.1 n) hp
  simp only at this
  rw [← this]
  change formalβ I F q n h = formalι I F q n (p.1 n)
  rw [← hh]
  rfl
end GroundTheory.Arith.SchemeCoh
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [IsProper (X ↘ Spec (.of A))] (hF : IsCoherent F)
include hF
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (q : ℕ) {x : ∀ n, Sheaf.H.{u} (modulesAb (quotPow I F n)) q}
    (hx : x ∈ towerLimit (E := fun m => Sheaf.H.{u} (modulesAb (quotPow I F m)) q)
      (formalτE I F q)) (n : ℕ) : x n ∈ LinearMap.range (formalβ I F q n) := by
  obtain ⟨c, hc⟩ := exists_towerComp_formalτQ_eq_zero I hF q
  exact mem_range_formalβ_of_mem_towerLimit hc hx n
end GroundTheory.Arith.SchemeCoh
