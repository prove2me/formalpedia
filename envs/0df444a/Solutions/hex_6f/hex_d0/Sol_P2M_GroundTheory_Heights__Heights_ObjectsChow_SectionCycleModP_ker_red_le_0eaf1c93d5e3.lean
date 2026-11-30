-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_ker_red_le_0eaf1c93d5e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:59:16.382059+00:00
-- url     : https://prove2.me/submissions/c63a4ae6-eb58-4093-a19d-192e659a003e

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hpF : ((p : ℤ) : F) = 0) {W : Ideal (MRing (PBlk n))}
    (hW : C (p : ℤ) ∈ W) : RingHom.ker (red n F) ≤ W := by
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr (by exact_mod_cast hpF)
  have hk : RingHom.ker (Int.castRingHom F) = Ideal.span {(p : ℤ)} := by
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, eq_intCast, CharP.intCast_eq_zero_iff F p]
  intro f hf
  have hf' : (renameEquiv ℤ (VerticalPartMultiplicity.eb n)).symm f ∈
      RingHom.ker (MvPolynomial.map (σ := Fin n) (Int.castRingHom F)) := hf
  rw [MvPolynomial.ker_map, hk, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hf'
  obtain ⟨q, hq⟩ := hf'
  have hfq : f = C (p : ℤ) * rename (VerticalPartMultiplicity.eb n) q := by
    have h1 := congrArg (renameEquiv ℤ (VerticalPartMultiplicity.eb n)) hq
    rw [AlgEquiv.apply_symm_apply] at h1
    rw [h1, map_mul]
    simp
  rw [hfq]
  exact W.mul_mem_right _ hW
end GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
