-- Prove2me | solution 1 for Formalism.L2.Col.Val.lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:39:08.996897+00:00
-- url     : https://prove2.me/submissions/98bd1817-ba7e-45b9-9806-868165bd0566

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Theorems.hex_65.hex_b4.Thm_Formalism_L2_Col_vl_natW_lamTrue
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_fc.hex_ca.Thm_Formalism_L2_Col_GSD_mem_intDel_iff
import Theorems.hex_46.hex_80.Thm_Formalism_L2_Col_rlc_dualSet
import Theorems.hex_a1.hex_e0.Thm_Formalism_L2_Col_vl_mem_delAtr_iff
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
  (hc : CMData X.F X.E) (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ)
include hX
namespace Formalism.L2.Col
namespace Val
theorem _root_.solution (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K)) (hpw : Function.Surjective pw)
    (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ)) (Q : ValCrd W Λ σ₀ u i) :
    Val.Lat W Λ hc σ₀ hσ u i Pl Q := by
  obtain ⟨⟨J, f, bad, emb, solution, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro x
  rw [(stepGSD W Λ u i).mem_intDel_iff (stepOk W Λ hX u i) (stepGSD W Λ u i).outSec x]
  have key := fun c : StCl W Λ u i => vl_mem_delAtr_iff Pl pw hval X.emb σ₀ hpw (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E)
    (W.lamTrue u i) (W.lamN u i) (vl_natW_lamTrue W u i) ((stepGSD W Λ u i).outSec.rep c).1.Lsh
    ((stepGSD W Λ u i).outSec.rep c).2.Lsh_lattice ((x : (stepGSD W Λ u i).D → (stepGSD W Λ u i).V) ((stepGSD W Λ u i).outSec.rep c))
  constructor
  · intro h w c B hB
    have hB' : IsLocBasis (Pl.resChar w) (dualSet (hc.sig : X.E →+* X.E) (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E)
        ((stepGSD W Λ u i).outSec.rep c).1.L) B := hB
    rw [rlc_dualSet hc (R.N i)] at hB'
    obtain ⟨P, hP, he⟩ := (key c).1 (h c) w B hB'
    exact ⟨P, hP, fun z => congrFun he z⟩
  · intro h c
    refine (key c).2 fun w B hB => ?_
    have hB' : IsLocBasis (Pl.resChar w) (dualSet (hc.sig : X.E →+* X.E) (1 : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E)
        ((stepGSD W Λ u i).outSec.rep c).1.L) B := by
      rw [rlc_dualSet hc (R.N i)]
      exact hB
    obtain ⟨P, hP, he⟩ := h w c B hB'
    exact ⟨P, hP, funext he⟩
end Val
end Formalism.L2.Col
