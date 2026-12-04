-- Prove2me | solution 1 for GlobalTheory.DelParam.dvd_piNorm_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:41.694485+00:00
-- url     : https://prove2.me/submissions/1895bdf6-99c7-439b-a424-782605f38f78

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8b.hex_69.Thm_GlobalTheory_CycFr_act_X
import Theorems.hex_d2.hex_db.Thm_GlobalTheory_CycFr_bin_nat
import Theorems.hex_8b.hex_42.Thm_GlobalTheory_CycFr_dvd_bin_sub
import Theorems.hex_52.hex_b8.Thm_GlobalTheory_Cyc_act_X
import Theorems.hex_48.hex_97.Thm_GlobalTheory_TorsionCard_red_val
import Theorems.hex_11.hex_96.Thm_P2M_GlobalTheory_WachTie____eq_7d657c97458e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {l : ℕ} [Fact l.Prime]
variable (χ : W.Gam →* ℤ_[l]ˣ)
variable [IsDomain O] [CharZero O] [Algebra ℤ_[l] O] (hp : PD.p = l)
  (hχ : ∀ g, algebraMap ℤ_[l] O (χ g : ℤ_[l]) = (W.χΓ g : O))
include hp hχ
namespace GlobalTheory.DelParam
theorem _root_.solution (ζ : O) (hζ : ζ ^ l = 1) :
    (X - C (ζ - 1) : O⟦X⟧) ∣ piNorm W - C (nrm W χ ζ) := by
  have h0 : ∀ k : ℕ, (X - C (ζ - 1) : O⟦X⟧) ∣ (1 + X) ^ k - C ζ ^ k := fun k => by
    convert sub_dvd_pow_sub_pow (1 + X : O⟦X⟧) (C ζ) k using 1
    rw [map_sub, map_one]; ring
  have h1 : (X - C (ζ - 1) : O⟦X⟧) ∣ (1 + X) ^ l ^ 1 - 1 := by
    have := h0 l
    rwa [← map_pow, hζ, map_one, ← pow_one l] at this
  rw [piNorm, nrm, map_prod, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
  refine Finset.prod_congr rfl fun δ _ => ?_
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, γ₀_eq W hp χ hχ, act_X]
  have h2 : (l : ℤ_[l]) ^ 1 ∣ (χ δ : ℤ_[l]) - (resid W χ δ : ℕ) := by
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_natCast, resid, ZMod.natCast_zmod_val, red_val, sub_self]
  have h3 := (h1.trans (dvd_bin_sub (O := O) 1 _ _ h2)).add (h0 (resid W χ δ))
  rw [bin_nat] at h3
  convert h3 using 1
  rw [map_sub, map_pow, map_one]; ring
end GlobalTheory.DelParam
