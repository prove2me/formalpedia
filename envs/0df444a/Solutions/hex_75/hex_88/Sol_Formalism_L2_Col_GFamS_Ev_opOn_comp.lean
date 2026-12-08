-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.opOn_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:01:14.812368+00:00
-- url     : https://prove2.me/submissions/b9ea748d-57d4-4ec2-acdf-1a1df737a576

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_e5.hex_d4.Thm_Formalism_L2_Col_GFamS_Ev_atPt_eq
import Theorems.hex_34.hex_ae.Thm_Formalism_L2_Col_GFam_Ev_atPt_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFamS.Ev
theorem _root_.solution (hf : F.Free) (δ δ' : F.Pt → F.Pt)
    (hδ' : ∀ (b : F.β) (g : F.G b) (d : F.D b), ∃ g' : F.G (δ' ⟨b, d⟩).1,
      δ' ⟨b, g • d⟩ = ⟨(δ' ⟨b, d⟩).1, g' • (δ' ⟨b, d⟩).2⟩ ∧ E.tr _ g' = E.tr b g) :
    E.opOn δ ∘ₗ E.opOn δ' = E.opOn fun p => δ' (δ p) := by
  ext Φ c : 2
  show E.trPt (δ (F.repPt c)) (E.atPt (δ' (F.repPt (F.cls (δ (F.repPt c))))) Φ) = E.atPt (δ' (δ (F.repPt c))) Φ
  generalize δ (F.repPt c) = p
  obtain ⟨b, d⟩ := p
  obtain ⟨g', h1, h2⟩ := hδ' b ((F.sec b).mv d) ((F.sec b).rep ((F.mem b).cls d))
  rw [(F.sec b).mv_smul d] at h1
  rw [h1]
  show E.tr b ((F.sec b).mv d) (E.atPt (δ' ⟨b, (F.sec b).rep ((F.mem b).cls d)⟩) Φ) = _
  generalize δ' ⟨b, (F.sec b).rep ((F.mem b).cls d)⟩ = q at g' h2
  obtain ⟨b', d'⟩ := q
  rw [E.atPt_eq hf Φ b' (g' • d') ((F.mem b').cls d') (g' * (F.sec b').mv d')
    (by rw [mul_smul, (F.sec b').mv_smul]), map_mul, h2]
  rfl
end Formalism.L2.Col.GFamS.Ev
