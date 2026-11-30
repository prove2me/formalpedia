-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_corankQ__27b14e3be31e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:28.943451+00:00
-- url     : https://prove2.me/submissions/4140c65e-542e-4229-9999-f6f0bd7e75a9

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Theorems.hex_50.hex_75.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fd_letter__92e142b8cfd8
import Theorems.hex_61.hex_ff.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_corank__bb76b52580e8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
variable {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hS : Formalism.MainNotions.RamifiedCoefficientChains.SetCS W d T₁ T₂ F b S η m) (i : ZMod n)
    (hi : (i.val + d) % 2 = 1) :
    finrank LL ↥((DcrisL PD T₂.ρ (W.emb i)).map (FilCris PD T₂.ρ (b i : ℤ)).mkQ) ≤ m := by
  have h := rk_corank₂ W hE hC hQ hS i hi
  haveI := rk_fd_letter₂ W hS i
  set D := DcrisL PD T₂.ρ (W.emb i) with hD
  set Fl := FilCris PD T₂.ρ (b i : ℤ) with hFl
  have hrn := LinearMap.finrank_range_add_finrank_ker (Fl.mkQ ∘ₗ D.subtype)
  have hr : LinearMap.range (Fl.mkQ ∘ₗ D.subtype) = D.map Fl.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : finrank LL ↥(LinearMap.ker (Fl.mkQ ∘ₗ D.subtype)) = finrank LL ↥(Fl ⊓ D) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← inf_top_eq (Submodule.comap D.subtype Fl),
      ← Submodule.comap_subtype_self D, ← Submodule.comap_inf]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
  rw [hr, hk] at hrn
  omega
end Formalism.MainNotions.N.Pv.LocalLengthBound
