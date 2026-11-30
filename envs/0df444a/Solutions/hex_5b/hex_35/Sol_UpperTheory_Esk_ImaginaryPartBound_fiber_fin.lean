-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.fiber_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:20.440143+00:00
-- url     : https://prove2.me/submissions/c40715ec-394a-4de5-9bf2-133ce8555a9a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_3a.hex_04.Thm_UpperTheory_Esk_ImaginaryPartBound_kap_lb
import Theorems.hex_9a.hex_8c.Thm_UpperTheory_Esk_ImaginaryPartBound_near_of
import Theorems.hex_5a.hex_4f.Thm_UpperTheory_Esk_ImaginaryPartBound_bound_im
import Theorems.hex_b5.hex_bc.Thm_UpperTheory_Esk_ImaginaryPartBound_htY_e
import Theorems.hex_f6.hex_60.Thm_UpperTheory_Esk_ImaginaryPartBound_e_ne
import Theorems.hex_ac.hex_20.Thm_UpperTheory_Esk_ImaginaryPartBound_sign_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (hB : B1b) (hC : B1c) (hE : E0d) (hM : Mult) (hD : D.Ax) (C c Cm : ℝ) (hc : 0 < c)
    (Ws : Set D.Om) (a : Gf) (k : D.Om × D.Om × (I → Bool)) :
    (Prod.fst '' {q | Good D C c Cm Ws a q ∧ key D q = k}).Finite := by
  classical
  have : Nontrivial I := hD.two
  rcases Set.eq_empty_or_nonempty {q | Good D C c Cm Ws a q ∧ key D q = k} with h0 | ⟨q0, hq0⟩
  · rw [h0, Set.image_empty]; exact Set.finite_empty
  have hq0' := hq0
  obtain ⟨⟨hfix0, hsg0, -, -, -⟩, hk0⟩ := hq0'
  have hhf : 0 < D.hf ![0, 1] (D.rep q0.1.2) := hD.pos _ e_ne _
  set B : ℝ := max 1 Cm / D.hf ![0, 1] (D.rep q0.1.2) with hBdef
  set U : ℝ := C * max 1 B with hUdef
  have hbox : ∀ q ∈ {q | Good D C c Cm Ws a q ∧ key D q = k}, q.1.2 = q0.1.2 ∧
      D.el q.1.1 • q.1.2 = D.el q0.1.1 • q0.1.2 ∧
      ∀ v, (|((q.2 : X I) v).1.re| ≤ C ∧ c ≤ |((q.2 : X I) v).1.im| ∧ |((q.2 : X I) v).1.im| ≤ U) ∧
        0 < ((q0.2 : X I) v).1.im * ((q.2 : X I) v).1.im := by
    rintro q ⟨⟨-, hsg, -, hht, -⟩, hk⟩
    have hkk := hk.trans hk0.symm
    simp only [key, Prod.mk.injEq] at hkk
    obtain ⟨e1, e2, e3⟩ := hkk
    refine ⟨e1, e2, fun v => ⟨⟨(hsg v).1, (hsg v).2.1, ?_⟩, ?_⟩⟩
    · have hP : (∏ u, |((q.2 : X I) u).1.im|) ≤ B := by
        rw [htY_e D, e1] at hht
        have hle : (∏ u, |((q.2 : X I) u).1.im|) * D.hf ![0, 1] (D.rep q0.1.2) ≤ max 1 Cm := by
          by_cases h1 : (∏ u, |((q.2 : X I) u).1.im|) * D.hf ![0, 1] (D.rep q0.1.2) ≤ 1
          · exact le_max_of_le_left h1
          · push Not at h1
            exact le_max_of_le_right (by nlinarith)
        rw [hBdef]
        exact (le_div_iff₀ hhf).mpr hle
      exact bound_im hc _ hsg B hP v
    · have := congrFun e3 v
      exact sign_pos ((q0.2 : X I) v).2 ((q.2 : X I) v).2 this.symm
  obtain ⟨v0⟩ : Nonempty I := inferInstance
  have hU : 0 < U := by
    have := ((hbox q0 hq0).2.2 v0).1
    linarith [this.2.1, this.2.2]
  set δ0 : ℝ := c ^ 2 / (C ^ 2 + U ^ 2) with hδ0def
  have hδ0 : 0 < δ0 := by positivity
  obtain ⟨C', hC'⟩ := hD.count q0.1.2 (δ0 ^ 2 / 4) C c (by positivity) hc
  have hfin := (hC' q0.2 hsg0).1
  refine (hfin.image (fun g : PG F => ((D.el q0.1.1 * g : PG F), q0.1.2) : PG F → D.Cj × D.Om)).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨e1, e2, hv⟩ := hbox q hq
  obtain ⟨⟨hfix, -, -, -, -⟩, -⟩ := hq
  refine ⟨(D.el q0.1.1)⁻¹ * D.el q.1.1, ⟨?_, ?_⟩, ?_⟩
  · have e2' : D.el q.1.1 • q0.1.2 = D.el q0.1.1 • q0.1.2 := by
      calc D.el q.1.1 • q0.1.2 = D.el q.1.1 • q.1.2 := by rw [e1]
        _ = _ := e2
    rw [mul_smul, e2', inv_smul_smul]
  · exact near_of D hB hC (D.el q0.1.1) (D.el q.1.1) q0.2 q.2 hfix0 hfix δ0 hδ0.le
      (fun v => kap_lb C c U hc _ _ ((hbox q0 hq0).2.2 v).1 (hv v).1 (hv v).2)
  · show ((D.el q0.1.1 * ((D.el q0.1.1)⁻¹ * D.el q.1.1) : PG F), q0.1.2) = q.1
    rw [mul_inv_cancel_left, ← e1]
    rfl
end UpperTheory.Esk.ImaginaryPartBound
