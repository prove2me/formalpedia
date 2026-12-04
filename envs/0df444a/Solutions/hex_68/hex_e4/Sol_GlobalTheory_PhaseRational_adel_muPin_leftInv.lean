-- Prove2me | solution 1 for GlobalTheory.PhaseRational.adel_muPin_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:26:16.378651+00:00
-- url     : https://prove2.me/submissions/d2022407-c176-45ca-b826-bb06f76c6edb

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Theorems.hex_59.hex_47.Thm_Formalism_L2_Pj_rdU_leftInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhaseRational
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.PhaseRational
theorem _root_.solution {C : Core D} (hL : LawsM C) {j : ℕ} (hj : InR D j) {σ : C.Q.c.F →+* ℂ} (hσ : GoodEmb C.Q.c σ)
    {W : HSp D} (hV : C.V j σ = W) (cc : (C.U j σ).Comp → ℂ) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hd : Dom a n)
    {f : C.R j} (hf : f ∈ sec (C.Q.Xo j) C.Q.c a n) : ∀ γ ∈ GQ W, ∀ g,
    adel W (castDict hV (C.dict j σ)) (muPin W (castDict hV (C.dict j σ)) (castDict hV (C.mu j σ)) cc) (rdU (C.U j σ) f) (γ * g) =
    adel W (castDict hV (C.dict j σ)) (muPin W (castDict hV (C.dict j σ)) (castDict hV (C.mu j σ)) cc) (rdU (C.U j σ) f) g := by
  subst hV
  intro γ hγ g
  obtain ⟨th, hr, -, hD⟩ := hL.dictU j hj σ hσ
  have h1 := rdU_leftInv (C.U j σ) (C.V j σ) (C.dict j σ) (C.mu j σ) (C.Kf j σ) th hr (hL.unf j hj σ hσ) hD
    (hL.muUnit j hj σ hσ) hd (hL.chiTriv j hj σ hσ a n hd) hf γ hγ g
  obtain ⟨γ', -, he⟩ := hD.1 γ hγ g
  have h2 : (C.dict j σ (γ * g)).1 = (C.dict j σ g).1 := by rw [he]
  show cc (C.dict j σ (γ * g)).1 * C.mu j σ (γ * g) * _ = cc (C.dict j σ g).1 * C.mu j σ g * _
  rw [mul_assoc, mul_assoc]
  exact congrArg₂ (· * ·) (congrArg cc h2) h1
end GlobalTheory.PhaseRational
