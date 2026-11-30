-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.Pm_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:48:53.231081+00:00
-- url     : https://prove2.me/submissions/60f4ea47-3565-424c-9aa2-994ac6172709

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Theorems.hex_50.hex_b7.Thm_PositivityTheory_HtPt_Sgp_co_surj
import Theorems.hex_77.hex_c9.Thm_PositivityTheory_HtPt_Sgp_sum_co_sub
import Theorems.hex_5e.hex_84.Thm_PositivityTheory_HtPt_Sgp_Pm_cz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable {R : Type} [CommRing R]
variable {σ : 𝓞 E →+* R} {s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution {p : ℕ} [NeZero p] {F : Type} [Field F] (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F)
    (φ : (Ix E n → ZMod p) ≃+ TestPt.NAdd E n p) (hφ : ∀ x, φ (co p x) = mkN p x) (χ : F → R)
    (hχ : ∀ a, χ (pq (Ideal.Quotient.mk _ a)) - σ a ∈ Ideal.span {(p : R)}) (k : Fin n) (x : Ix E n → ZMod p) :
    (∑ j, Pm n σ k j * ((x j).val : R)) - χ (((TestPt.fromNAdd pq).comp φ.toAddMonoidHom) x k) ∈
      Ideal.span {(p : R)} := by
  obtain ⟨x, rfl⟩ := co_surj p x
  have h1 := sum_co_sub p (Pm n σ k) x
  rw [Pm_cz] at h1
  have h2 : ((TestPt.fromNAdd pq).comp φ.toAddMonoidHom) (co p x) k = pq (Ideal.Quotient.mk _ (x k)) := by
    change TestPt.fromNAdd pq (φ (co p x)) k = _
    rw [hφ]; rfl
  rw [h2]
  convert Ideal.sub_mem _ h1 (hχ (x k)) using 1
  ring
end PositivityTheory.HtPt.Sgp
