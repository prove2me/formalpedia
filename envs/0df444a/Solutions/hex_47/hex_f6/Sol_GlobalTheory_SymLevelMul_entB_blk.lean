-- Prove2me | solution 1 for GlobalTheory.SymLevelMul.entB_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:34.263805+00:00
-- url     : https://prove2.me/submissions/a70b7a8d-f71c-4877-a50c-786e3875e160

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
import Theorems.hex_0a.hex_0c.Thm_GlobalTheory_SymLevelMul_entB_eq
import Theorems.hex_9b.hex_38.Thm_GlobalTheory_SymLevelMul_co_of_mem_flagS
import Theorems.hex_ca.hex_24.Thm_GlobalTheory_SymLevelMul_bvec_mem_flagS
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_SymLevelInv_symIdx_cases
import Theorems.hex_4d.hex_e8.Thm_GlobalTheory_SymLevelInv_symmetricBlockBoundary_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.SymLevelMul
theorem _root_.solution (hq : q ≠ 0) (hP : (q : 𝓞 E) ∈ P.asIdeal) {k₀ rS r t n c : ℕ} (hk : k₀ ≤ n) (hr : k₀ + rS < r)
    {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ JGsym P q k₀ rS r t n c) (i : ℕ)
    (l l' : ℕ) (hl : l < n + c) (hl' : l' < r + i * t) (h : r + i * t ≤ l) :
    redP P (entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap l l') = 0 := by
  have key : ∀ x, bd5 k₀ rS (r + i * t) ≤ symIdx k₀ rS x ↔ r + i * t ≤ x := by
    intro x
    have e1 := symIdx_cases k₀ rS x
    have e2 := symmetricBlockBoundary_cases k₀ rS (r + i * t)
    generalize i * t = m at *
    omega
  have h0 : bvecG E q k₀ n c l' ∈ flagS P q k₀ rS n c (r + i * t) :=
    bvec_mem_flagS hq hk (by omega) (by rw [key]; omega)
  have h1 := (hg.2.1 (r + i * t) ⟨i, rfl⟩ _).2 h0
  rw [entB_eq hq]
  exact (co_of_mem_flagS hq hP hk h1 hl ((key l).2 h)).2
end GlobalTheory.SymLevelMul
