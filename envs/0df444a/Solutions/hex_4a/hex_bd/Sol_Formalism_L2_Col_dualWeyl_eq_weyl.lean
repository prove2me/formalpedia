-- Prove2me | solution 1 for Formalism.L2.Col.dualWeyl_eq_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:30:08.832283+00:00
-- url     : https://prove2.me/submissions/40d20468-ab2a-4bda-b9ba-6d01485dd7c9

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_a5.hex_0f.Thm_Formalism_L2_Col_map_mem_weyl
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_cc.hex_b4.Thm_Formalism_GradedWeylDivisibility_ldlat_map_bidet
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_08.hex_0b.Thm_Formalism_GradedWeylDivisibility_weylRational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (K : Type) [Field K] [CharZero K] {r m : ℕ} (hm : m ≤ r) (ν : Fin m → ℕ) (hν : Antitone ν) :
    Formalism.GradedWeylDivisibility.dualWeyl K r m ν = Formalism.GradedWeylDivisibility.weyl K r m hm ν := by
  refine le_antisymm ?_ (Formalism.GradedWeylDivisibility.weylLeDual K r m hm ν hν)
  obtain ⟨b, hb, hb2⟩ := Formalism.GradedWeylDivisibility.sSBasis K r m ν
  rw [← hb.2.1, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨-, -, N, sz, hsz, I, hsh, -, hbi⟩ := hb2 i
  have h1 : Formalism.GradedWeylDivisibility.bideterminant ℤ sz hsz I ∈ Formalism.GradedWeylDivisibility.dualWeyl ℤ r m ν := by
    rw [← hsh]; exact Formalism.GradedWeylDivisibility.bidetMem ℤ r m N sz hsz I
  obtain ⟨c, hc, h2⟩ := Formalism.GradedWeylDivisibility.weylRational r m hm ν hν _ h1
  have h3 := map_mem_weyl (S := K) hm ν _ h2
  rw [map_zsmul, Formalism.GradedWeylDivisibility.ldlat_map_bidet, ← hbi, ← Int.cast_smul_eq_zsmul K] at h3
  have hc' : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc
  have := Submodule.smul_mem _ ((c : K)⁻¹) h3
  rwa [smul_smul, inv_mul_cancel₀ hc', one_smul] at this
end Formalism.L2.Col
