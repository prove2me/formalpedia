-- Prove2me | solution 1 for P2M_LateralTheory_E_EmbedNonDeg__int_A_f831866ff3b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:08.897378+00:00
-- url     : https://prove2.me/submissions/18d20b44-d6fd-4235-947a-44881b21bc87

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂
namespace LateralTheory.E.EmbedNonDeg₂
theorem _root_.solution {A S K : Type} [CommRing A] [CommRing S] [Field K] [Algebra A K]
    (f : A →+* S) (hf : f.IsIntegral) (φ : S →+* K) (hc : ∀ a, φ (f a) = algebraMap A K a) (x : S) :
    IsIntegral A (φ x) := by
  obtain ⟨P, hm, hP⟩ := hf x
  refine ⟨P, hm, ?_⟩
  have : algebraMap A K = φ.comp f := RingHom.ext fun a => (hc a).symm
  rw [this, ← Polynomial.hom_eval₂, hP, map_zero]
end LateralTheory.E.EmbedNonDeg₂
