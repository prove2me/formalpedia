-- Prove2me | solution 1 for GlobalTheory.ThetaMove.CommonRef.full_of_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:16:59.093657+00:00
-- url     : https://prove2.me/submissions/6003738f-ab4a-45c9-bac3-09a34ff0b3fc

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_0a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatSmulMemOfFg
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
import Theorems.hex_fb.hex_5b.Thm_GlobalTheory_ThetaMove_CommonRef_exists_nat_mul_integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.CommonRef
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W] [Module E W] [IsScalarTower (𝓞 E) E W]
theorem solution {M : Submodule (𝓞 E) W} (hM : Submodule.span E (M : Set W) = ⊤) : Full M := by
  intro x
  have hx : x ∈ Submodule.span E (M : Set W) := hM ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, Nat.one_pos, by simpa using hx⟩
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add]
    refine M.add_mem ?_ ?_
    · rw [Nat.cast_mul, mul_comm, mul_smul]; exact M.smul_mem _ hx
    · rw [Nat.cast_mul, mul_smul]; exact M.smul_mem _ hy
  | smul a x _ hx =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, r, hr⟩ := exists_nat_mul_integral a
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have : ((n * m : ℕ) : 𝓞 E) • a • x = r • (n : 𝓞 E) • x := by
      simp only [← algebraMap_smul E (_ : 𝓞 E), smul_smul, map_natCast, ← hr]
      congr 1
      push_cast
      ring
    rw [this]
    exact M.smul_mem _ hx
