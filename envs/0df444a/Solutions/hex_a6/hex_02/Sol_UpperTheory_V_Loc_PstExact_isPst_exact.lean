-- Prove2me | solution 1 for UpperTheory.V.Loc.PstExact.isPst_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:22:01.93329+00:00
-- url     : https://prove2.me/submissions/021fef40-84a6-44f0-8446-27d675ae614b

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_69.hex_97.Thm_UpperTheory_V_Loc_PstExact_dmap_exact
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_Pst_isPst_iff
import Theorems.hex_1b.hex_44.Thm_GlobalTheory_Pst_stRegular
import Theorems.hex_94.hex_2c.Thm_GlobalTheory_T_finrank_dpst_unramified_le_dim_representation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
  {V₀ V₁ V₂ : Type} [AddCommGroup V₀] [Module ↥LL.1 V₀] [Module ℚ_[l] V₀] [IsScalarTower ℚ_[l] ↥LL.1 V₀]
  [AddCommGroup V₁] [Module ↥LL.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥LL.1 V₁]
  [AddCommGroup V₂] [Module ↥LL.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥LL.1 V₂]
  {ρ₀ : Representation ↥LL.1 ↥(GK K) V₀} {ρ₁ : Representation ↥LL.1 ↥(GK K) V₁}
  {ρ₂ : Representation ↥LL.1 ↥(GK K) V₂}
variable {i : V₀ →ₗ[↥LL.1] V₁} {p : V₁ →ₗ[↥LL.1] V₂} (hi : ∀ g v, i (ρ₀ g v) = ρ₁ g (i v))
  (hp : ∀ g v, p (ρ₁ g v) = ρ₂ g (p v))
variable [FiniteDimensional ↥LL.1 V₀] [FiniteDimensional ↥LL.1 V₁] [FiniteDimensional ↥LL.1 V₂]
include hi
namespace UpperTheory.V.Loc.PstExact
theorem _root_.solution {AI : LocAinf l P} (T : LocTied l P AI) (h1 : Function.Injective i) (h2 : Function.Exact i p)
    (h3 : Function.Surjective p) (hV : IsPst P ρ₁) :
    IsPst P ρ₀ ∧ IsPst P ρ₂ ∧ Function.Surjective (dmap P hp) := by
  obtain ⟨hdom, hfrac, -⟩ := GlobalTheory.Pst.stRegular l P AI ⟨T⟩
  haveI := LL.2
  haveI : FiniteDimensional ℚ_[l] V₀ := Module.Finite.trans ↥LL.1 V₀
  haveI : FiniteDimensional ℚ_[l] V₁ := Module.Finite.trans ↥LL.1 V₁
  haveI : FiniteDimensional ℚ_[l] V₂ := Module.Finite.trans ↥LL.1 V₂
  have b₀ := GlobalTheory.T.finrank_dpst_unramified_le_dim_representation P hdom hfrac ρ₀
  have b₂ := GlobalTheory.T.finrank_dpst_unramified_le_dim_representation P hdom hfrac ρ₂
  haveI f₀ : FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₀) :=
    Module.rank_lt_aleph0_iff.mp (b₀.trans_lt (Cardinal.natCast_lt_aleph0))
  haveI f₂ : FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₂) :=
    Module.rank_lt_aleph0_iff.mp (b₂.trans_lt (Cardinal.natCast_lt_aleph0))
  haveI := hV.finite
  rw [← finrank_eq_rank, Nat.cast_le] at b₀ b₂
  have b₁ := ((isPst_iff P ρ₁).1 hV).2
  obtain ⟨e1, e2⟩ := dmap_exact P hi hp h1 h2
  have e1' : Function.Injective (dUr P hi) := e1
  have e2' : Function.Exact (dUr P hi) (dUr P hp) := e2
  have h4 := (dUr P hp).finrank_range_add_finrank_ker
  rw [e2'.linearMap_ker_eq, LinearMap.finrank_range_of_inj e1'] at h4
  have hex : Function.Exact (i.restrictScalars ℚ_[l]) (p.restrictScalars ℚ_[l]) := h2
  have h5 := (p.restrictScalars ℚ_[l]).finrank_range_add_finrank_ker
  rw [hex.linearMap_ker_eq, LinearMap.finrank_range_of_inj (f := i.restrictScalars ℚ_[l]) h1,
    (LinearMap.range_eq_top (f := p.restrictScalars ℚ_[l])).2 h3, finrank_top] at h5
  have h6 := (LinearMap.range (dUr P hp)).finrank_le
  refine ⟨(isPst_iff P ρ₀).2 ⟨f₀, by omega⟩, (isPst_iff P ρ₂).2 ⟨f₂, by omega⟩, ?_⟩
  exact (LinearMap.range_eq_top (f := dUr P hp)).1 (Submodule.eq_top_of_finrank_eq (by omega))
end UpperTheory.V.Loc.PstExact
