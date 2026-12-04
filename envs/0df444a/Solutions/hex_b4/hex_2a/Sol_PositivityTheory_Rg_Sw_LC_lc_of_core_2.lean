-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.LC.lc_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:57.244273+00:00
-- url     : https://prove2.me/submissions/5ac08663-1990-4bbb-bbbf-c4a33fa3ad4e

import Definitions.hex_8e.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_NullSecKAlg
import Definitions.hex_3b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_MapDomainFlpFlp
import Definitions.hex_54.hex_89.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_HopPderivComm
import Definitions.hex_13.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_FockMomOfBasic
import Definitions.hex_af.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_NullStable
import Definitions.hex_62.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PderivComm
import Definitions.hex_7c.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_MomLin
import Definitions.hex_18.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_LcOfCore
import Theorems.hex_ba.hex_0a.Thm_PositivityTheory_Rg_Sw_LC_Basic_DegLT_add
import Theorems.hex_71.hex_9d.Thm_PositivityTheory_Rg_Sw_LC_Basic_fockBasic
import Theorems.hex_b1.hex_08.Thm_PositivityTheory_Rg_Sw_LC_NullS_nullStable
import Theorems.hex_85.hex_2b.Thm_PositivityTheory_Rg_Sw_LC_flip_flip
import Theorems.hex_8c.hex_56.Thm_PositivityTheory_Rg_Sw_LC_fockBasic
import Theorems.hex_fe.hex_e7.Thm_PositivityTheory_Rg_Sw_LC_fockHOp_of
import Theorems.hex_bb.hex_14.Thm_PositivityTheory_Rg_Sw_LC_fockK_of
import Theorems.hex_7c.hex_2a.Thm_PositivityTheory_Rg_Sw_LC_fockMom_of_basic
import Theorems.hex_d9.hex_09.Thm_PositivityTheory_Rg_Sw_LC_momLin
import Theorems.hex_c8.hex_12.Thm_PositivityTheory_Rg_Sw_LC_nullStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.Rg.Sw.LC.flip_flip


section
namespace PositivityTheory.Rg.Sw.LC
private theorem nullSec_add' {m n : ℕ} {ε : Fin m → Bool} {c : ℝ} (hc : 0 < c) {P Q : PX m n}
    (hP : NullSec ε c P) (hQ : NullSec ε c Q) : NullSec ε c (P + Q) := by
  intro R hR
  rw [mul_add, (momLin m n c hc (R * P) (R * Q) 1).1, hP R hR, hQ R hR, add_zero]
private theorem nullSec_smul' {m n : ℕ} {ε : Fin m → Bool} {c : ℝ} (hc : 0 < c) {P : PX m n}
    (r : ℂ) (hP : NullSec ε c P) : NullSec ε c (r • P) := by
  intro R hR
  rw [mul_smul_comm, (momLin m n c hc (R * P) 0 r).2, hP R hR, mul_zero]
private theorem nullSec_fock_apply_of_mem_kAlg {m n : ℕ} {ε : Fin m → Bool} {c : ℝ} (hc : 0 < c)
    (w : Module.End ℂ (PX m n)) (hw : w ∈ kAlg ε) :
    ∀ p : PX m n, NullSec ε c (fock c p) → NullSec ε c (fock c (w p)) := by
  have hlin := (fockBasic m n c hc).1
  obtain ⟨a₁, a₂, a₃, a₄, a₅, hk⟩ := fockK_of fockBasic m n ε c hc
  have hN := nullStable m n ε c hc
  have hw' : w ∈ Algebra.adjoin ℂ (Set.range fun ij : Fin n × Fin n => KopL ε ij.1 ij.2) := hw
  clear hw
  induction hw' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    intro p hp
    show NullSec ε c (fock c (KopL ε i j p))
    rw [hk i j p]
    obtain ⟨h1, h2, h3, h4⟩ := hN i j _ hp
    exact nullSec_add' hc (nullSec_add' hc (nullSec_add' hc (nullSec_add' hc
      (nullSec_smul' hc _ h4) (nullSec_smul' hc _ h1)) (nullSec_smul' hc _ h2))
      (nullSec_smul' hc _ h3)) (nullSec_smul' hc _ hp)
  | algebraMap r =>
    intro p hp
    rw [Module.algebraMap_end_apply, hlin.map_smul]
    exact nullSec_smul' hc r hp
  | add x y _ _ hx hy =>
    intro p hp
    rw [LinearMap.add_apply, hlin.map_add]
    exact nullSec_add' hc (hx p hp) (hy p hp)
  | mul x y _ _ hx hy =>
    intro p hp
    exact hx _ (hy p hp)
end PositivityTheory.Rg.Sw.LC
end

set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
namespace PositivityTheory.Rg.Sw.LC
theorem _root_.solution (hC : CoreLC) : PositivityTheory.Rg.Sw.LC := by
  intro m n ε c hc lam hlam P hP
  obtain ⟨hlin, hbij, -⟩ := fockBasic m n c hc
  let F : PX m n →ₗ[ℂ] PX m n := hlin.mk' _
  let Λ : PX m n →ₗ[ℂ] ℂ := lam.comp F
  have hΛ : ∀ (a b : Fin m) (p : PX m n), Λ (Dop ε c a b p) = 0 := by
    intro a b p
    show lam (fock c (Dop ε c a b p)) = 0
    rw [← fockHOp_of fockBasic m n ε c hc a b p]
    exact hlam a b _
  obtain ⟨p, rfl⟩ := hbij.2 P
  obtain ⟨w, hw, hval⟩ := hC m n ε c hc Λ hΛ p
  have h1 : lam (fock c p) = contr c (w p) := hval
  rw [h1]
  have hM := fockMom_of_basic fockBasic m n c hc
  have h0 : mom c (fock c (w p)) = 0 := by
    simpa using nullSec_fock_apply_of_mem_kAlg hc w hw p hP 1 (Subalgebra.one_mem _)
  rw [hM.2] at h0
  exact (mul_eq_zero.mp h0).resolve_left hM.1
end PositivityTheory.Rg.Sw.LC
