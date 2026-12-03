-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.FfG_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:43:47.249923+00:00
-- url     : https://prove2.me/submissions/835eae16-8011-4ea8-a8a9-3fd4421cb658

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
variable {O : Type} [CommRing O] [IsDomain O] {Γ : Type} [Group Γ]
  {L : Type} [AddCommGroup L] [Module O L]
  {V : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  {M : Type} [AddCommGroup M] [Module O M]
  (ρL : Representation O Γ L) (ρV : Representation O Γ V) (ρM : Representation O Γ M)
  (iL : L →ₗ[O] V) (qV : V →ₗ[O] M) (Zf : Submodule (FractionRing O) (Γ → V))
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (hB : ∀ v : V, coD0 ρV v ∈ Zf) (hiL : ∀ g m, iL (ρL g m) = ρV g (iL m))
    (c : O) (z : H1z ρL) (hc : c ≠ 0) (hz : c • z ∈ FfG ρL iL Zf) : z ∈ FfG ρL iL Zf := by
  obtain ⟨z₀, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  unfold FfG at hz ⊢
  rw [Submodule.mem_map] at hz
  obtain ⟨w, hw, hwz⟩ := hz
  rw [← Submodule.Quotient.mk_smul, Submodule.mkQ_apply, Submodule.Quotient.eq] at hwz
  rw [Submodule.mem_comap] at hwz hw
  unfold coB1 at hwz
  rw [LinearMap.mem_range] at hwz
  obtain ⟨m, hm⟩ := hwz
  apply Submodule.mem_map_of_mem
  rw [Submodule.mem_comap]
  unfold finPreG at hw ⊢
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hw ⊢
  have hc' : algebraMap O (FractionRing O) c ≠ 0 := by
    intro h0
    exact hc ((IsFractionRing.injective O (FractionRing O)) (by rw [h0, map_zero]))
  have key : LinearMap.compLeft iL Γ (z₀ : Γ → L) =
      (algebraMap O (FractionRing O) c)⁻¹ • (LinearMap.compLeft iL Γ (w : Γ → L) - coD0 ρV (iL m)) := by
    funext g
    have hmg : ρL g m - m = (w : Γ → L) g - c • (z₀ : Γ → L) g := congrFun hm g
    show iL ((z₀ : Γ → L) g) = (algebraMap O (FractionRing O) c)⁻¹ • (iL ((w : Γ → L) g) - (ρV g (iL m) - iL m))
    rw [← hiL, ← map_sub, ← map_sub, hmg, sub_sub_cancel, map_smul,
      ← algebraMap_smul (FractionRing O) c (iL ((z₀ : Γ → L) g)), smul_smul, inv_mul_cancel₀ hc', one_smul]
  have hfin : LinearMap.compLeft iL Γ (z₀ : Γ → L) ∈ Zf := by
    rw [key]
    exact Zf.smul_mem _ (Zf.sub_mem hw (hB _))
  exact hfin
end Formalism.MainNotions.N.KFin
