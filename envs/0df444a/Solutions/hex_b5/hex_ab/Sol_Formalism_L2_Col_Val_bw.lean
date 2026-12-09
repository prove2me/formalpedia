-- Prove2me | solution 1 for Formalism.L2.Col.Val.bw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:02:43.278189+00:00
-- url     : https://prove2.me/submissions/ec429a90-244b-4d86-b338-1d26da266aa5

import Definitions.hex_c1.hex_01.Def_Formalism_LocalToGlobal_Columns_TiedValBw
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_77.hex_a0.Def_Formalism_LocalToGlobal_Columns_TiedValBwP
import Theorems.hex_47.hex_69.Thm_Formalism_L2_Col_mem_localization_stepLattice_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat
import Theorems.hex_aa.hex_87.Thm_Formalism_L2_Col_rlc_span_dualSet
import Theorems.hex_3b.hex_dc.Thm_Formalism_L2_Col_vb_mem_locP_BvLat_iff
import Theorems.hex_f5.hex_db.Thm_Formalism_L2_Col_vl_mem_span_intW_iff
import Theorems.hex_65.hex_b4.Thm_Formalism_L2_Col_vl_natW_lamTrue
import Theorems.hex_15.hex_b4.Thm_Formalism_L2_Col_vl_resChar_mem
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ)
namespace Formalism.L2.Col
namespace Val
theorem _root_.solution (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K))
    (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ)) (Q : ValCrd W Λ σ₀ u i)
    (Pv : {P // P ∈ Pr.vT u} → Ideal (𝓞 X.E)) (hPv : ∀ v, Pv v = v.1.asIdeal) :
    Val.Bw W Λ hc hX hPr σ₀ hσ u i Pl pw Q Pv := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  obtain rfl : Pv = fun v => v.1.asIdeal := funext hPv
  intro w hw hs v x
  have := hX.nonempty_Tau
  have hT : (Pr.T u : 𝓞 X.K) ∈ (pw w).asIdeal := hw ▸ vl_resChar_mem Pl pw hval w
  have htau : tauOfR hX hPr u (pw w) v = tauOfC (pw w) v.1 := by
    unfold tauOfR
    rw [dif_pos hT]
    rfl
  rw [vl_mem_span_intW_iff Pl pw hval w (stepBv W Λ u i v) x, mem_localization_stepLattice_iff W Λ hX u i (pw w) v x]
  refine forall_congr' fun c => ?_
  refine (vb_mem_locP_BvLat_iff W hX hPr σ₀ Pl pw hval u i (W.lamN u i) (vl_natW_lamTrue W u i) w hw hs v
    ((stepGSD W Λ u i).outSec.rep c)
    ((x : (stepGSD W Λ u i).D → (stepGSD W Λ u i).V) ((stepGSD W Λ u i).outSec.rep c))).trans ?_
  have hd : dualL (hc.sig : X.E →+* X.E) (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E) ((stepGSD W Λ u i).outSec.rep c).1.L =
      ((stepGSD W Λ u i).outSec.rep c).1.Lsh := rlc_span_dualSet hc (R.N i) _
  constructor
  · intro h B B' hB hB'
    have hB1 : IsLocBasis (Pr.T u) (dualL (hc.sig : X.E →+* X.E) (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E)
        ((stepGSD W Λ u i).outSec.rep c).1.L : Set (Fin (R.N i) → X.E)) B := hB
    have hB2 : IsLocBasis (Pr.T u) ((((stepGSD W Λ u i).outSec.rep c).1.L ⊔ v.1.asIdeal •
        dualL (hc.sig : X.E →+* X.E) (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E) ((stepGSD W Λ u i).outSec.rep c).1.L :
        Submodule (𝓞 X.E) (Fin (R.N i) → X.E)) : Set (Fin (R.N i) → X.E)) B' := hB'
    rw [hd] at hB1 hB2
    obtain ⟨P, hP, he⟩ := h B B' hB1 hB2
    refine ⟨P, hP, fun z => ?_⟩
    rw [htau]
    exact congrFun he z
  · intro h B B' hB hB'
    have hB1 : IsLocBasis (Pr.T u) (dualL (hc.sig : X.E →+* X.E) (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E)
        ((stepGSD W Λ u i).outSec.rep c).1.L : Set (Fin (R.N i) → X.E)) B := by
      rw [hd]; exact hB
    have hB2 : IsLocBasis (Pr.T u) ((((stepGSD W Λ u i).outSec.rep c).1.L ⊔ v.1.asIdeal •
        dualL (hc.sig : X.E →+* X.E) (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E) ((stepGSD W Λ u i).outSec.rep c).1.L :
        Submodule (𝓞 X.E) (Fin (R.N i) → X.E)) : Set (Fin (R.N i) → X.E)) B' := by
      rw [hd]; exact hB'
    obtain ⟨P, hP, he⟩ := h B B' hB1 hB2
    rw [htau] at he
    exact ⟨P, hP, funext he⟩
end Val
end Formalism.L2.Col
