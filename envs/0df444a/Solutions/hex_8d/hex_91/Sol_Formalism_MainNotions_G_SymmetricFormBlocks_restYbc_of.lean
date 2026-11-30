-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restYbc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:39:22.420052+00:00
-- url     : https://prove2.me/submissions/3323b3be-d18c-419a-b33a-9c8f421e9d5c

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Theorems.hex_48.hex_48.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_C_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (hF : RestFunY) (hD : RestDecomp) (hC : RestClear) : RestYbc := by
  intro O _ _ p _ ι N r _ LL q J M y hy
  have hyK : y ∈ Yjt (KK O) (r := r) LL J M := hy.1
  obtain ⟨n, b, f, hf, hdec⟩ := hD O p ι _ y
  rw [hdec]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  have h1 := hF O p ι N r LL q J M (f k) (hf k) y hyK
  obtain ⟨e, he⟩ := hC p N r (gmL LL) q J M _ h1
  have hp0 : ((p : ℚ_[p]) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have e1 : map ι (cmap (f k) y) = (ι ((p : ℚ_[p]) ^ e))⁻¹ • map ι (((p : ℚ_[p]) ^ e) • cmap (f k) y) := by
    rw [MvPolynomial.smul_eq_C_mul (a := (ι ((p : ℚ_[p]) ^ e))⁻¹), MvPolynomial.smul_eq_C_mul (a := (p : ℚ_[p]) ^ e), map_mul,
      map_C, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ((map_ne_zero ι).2 hp0), C_1, one_mul]
  rw [e1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, he, rfl⟩)
end Formalism.MainNotions.G.SymmetricFormBlocks
