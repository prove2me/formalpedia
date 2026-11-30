-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.formsFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:14:12.428808+00:00
-- url     : https://prove2.me/submissions/42b74353-27d2-44f0-abbd-5dd60b8e90a5

import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_FormsFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Tf.FormsFin := by
  intro Γ G V _ _ _ _ _ B hB
  obtain ⟨S, hS⟩ := hB.cls
  let L : B.Forms →ₗ[ℂ] (S → V) :=
    (LinearMap.funLeft ℂ V (fun s : S => (s : G))).comp B.Forms.subtype
  refine Module.Finite.of_injective L ?_
  intro φ ψ h
  apply Subtype.ext
  funext g
  obtain ⟨γ, s, hs, u, hu, rfl⟩ := hS g
  have hsv : φ.1 s = ψ.1 s := congrFun h ⟨s, hs⟩
  have e1 : φ.1 (B.ι γ * s * u) = (B.ω ⟨u, hu⟩ : ℂ) • φ.1 (B.ι γ * s) := φ.2.2 _ ⟨u, hu⟩
  have e2 : ψ.1 (B.ι γ * s * u) = (B.ω ⟨u, hu⟩ : ℂ) • ψ.1 (B.ι γ * s) := ψ.2.2 _ ⟨u, hu⟩
  have f1 : φ.1 (B.ι γ * s) = B.W γ (φ.1 s) := φ.2.1 γ s
  have f2 : ψ.1 (B.ι γ * s) = B.W γ (ψ.1 s) := ψ.2.1 γ s
  rw [e1, e2, f1, f2, hsv]
end UpperTheory.V.Z.Sym.Tf
