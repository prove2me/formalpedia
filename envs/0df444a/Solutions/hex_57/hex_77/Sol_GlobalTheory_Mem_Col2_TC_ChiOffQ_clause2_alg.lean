-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChiOffQ.clause2_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:50:13.383465+00:00
-- url     : https://prove2.me/submissions/c94be559-37a9-4921-8b5e-5e62942d7b4e

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChiOffQ
namespace GlobalTheory.Mem.Col2.TC.ChiOffQ
theorem _root_.solution {G B : Type} [Group G] [Group B] (ψ : G →* B) (ρ : G →* G) (χ1 : B →* ℂˣ) (chiJ : G →* ℂˣ)
    (κ : G) (κ' : B) (hρ : ρ κ = κ) (hψ : ψ κ = κ') : ((χ1.comp ψ) * chiJ * (chiJ.comp ρ)⁻¹) κ = χ1 κ' := by
  rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, hρ, hψ,
    mul_inv_cancel_right]
end GlobalTheory.Mem.Col2.TC.ChiOffQ
