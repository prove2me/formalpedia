-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_cycles_f_eq_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:54:49.726539+00:00
-- url     : https://prove2.me/submissions/4aa048f2-ee85-45ed-9d57-856f03042a28

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
variable {SM SN : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)}
  {P : CochainComplex (ModuleCat.{u} k) ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hS : SM.ShortExact) (r : ℕ) (x₃ : SM.X₃.cycles r)
    (x₂ : SM.X₂.X r) (hx₂ : (SM.g.f r).hom x₂ = (SM.X₃.iCycles r).hom x₃) :
    ∃ x₁ : SM.X₁.cycles (r + 1),
      (SM.f.f (r + 1)).hom ((SM.X₁.iCycles (r + 1)).hom x₁) = (SM.X₂.d r (r + 1)).hom x₂ := by
  have hn := (HomologicalComplex.shortExact_iff_degreewise_shortExact SM).1 hS (r + 1)
  have e := hn.exact
  rw [ShortComplex.moduleCat_exact_iff] at e
  obtain ⟨y, hy⟩ := e ((SM.X₂.d r (r + 1)).hom x₂) (by
    change (SM.g.f (r + 1)).hom ((SM.X₂.d r (r + 1)).hom x₂) = 0
    rw [← hom_apply_hom_apply_eq_of_comp_eq (SM.g.comm r (r + 1)) x₂, hx₂, iCycles_d_apply])
  have hy' : (SM.X₁.d (r + 1) (r + 1 + 1)).hom y = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply r (r + 1) x₂ y hy (r + 1 + 1)
  obtain ⟨x₁, hx₁⟩ := exists_iCycles_eq (K := SM.X₁) y (by rw [CochainComplex.next]; exact hy')
  exact ⟨x₁, by rw [hx₁]; exact hy⟩
end GroundTheory.ProfCoh
