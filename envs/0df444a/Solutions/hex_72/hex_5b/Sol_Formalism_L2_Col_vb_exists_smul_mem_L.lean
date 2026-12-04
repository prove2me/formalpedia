-- Prove2me | solution 1 for Formalism.L2.Col.vb_exists_smul_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:19.317723+00:00
-- url     : https://prove2.me/submissions/75e3b357-3ae9-45c6-8200-428373f3dc00

import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Theorems.hex_9d.hex_b9.Thm_Formalism_L2_Col_Deco_Ok_Lsh_le_at
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
  {d : Deco E n ST SG} {a : 𝓞 E}
namespace Formalism.L2.Col
theorem _root_.solution (hd : d.Ok) (ha : SepElt ST a) (P : ST) {y : Sp E n} (hy : y ∈ d.kerAt P) :
    ∃ s : 𝓞 E, s ∉ P.1.asIdeal ∧ s • y ∈ d.L := by
  classical
  obtain ⟨hyN, hyf⟩ := (hd.mem_kerAt P y).1 hy
  choose p hp hpP using fun Q : {Q : ST // Q ≠ P} =>
    exists_mem_notMem (P := Q.1.1) (Q := P.1) (fun e => Q.2 (Subtype.ext e))
  refine ⟨∏ Q, p Q, ?_, ?_⟩
  · intro h
    obtain ⟨Q, -, hQ⟩ := (P.1.isPrime.prod_mem_iff).1 h
    exact hpP Q hQ
  · refine (hd.mem_L _).2 ⟨Submodule.smul_mem _ _ hyN, fun Q => ?_⟩
    rw [hd.f_smul Q _ y (hd.Lsh_le_at ha Q (hd.N_le_Lsh hyN))]
    by_cases hQ : Q = P
    · subst hQ
      rw [hyf, mul_zero]
    · have h1 : (∏ Q, p Q) ∈ Q.1.asIdeal := by
        rw [← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ (⟨Q, hQ⟩ : {Q : ST // Q ≠ P}))]
        exact Ideal.mul_mem_right _ _ (hp ⟨Q, hQ⟩)
      rw [Ideal.Quotient.eq_zero_iff_mem.2 h1, zero_mul]
end Formalism.L2.Col
