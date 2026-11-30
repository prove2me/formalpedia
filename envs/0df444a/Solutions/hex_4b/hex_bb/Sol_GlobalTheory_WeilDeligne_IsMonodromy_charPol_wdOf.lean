-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.IsMonodromy.charPol_wdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:34:02.26795+00:00
-- url     : https://prove2.me/submissions/6c206f50-7561-4baa-9ce7-d272a2493f72

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_1a.hex_85.Thm_GlobalTheory_WeilDeligne_charpoly_toEndC
import Theorems.hex_d4.hex_af.Thm_GlobalTheory_WeilDeligne_IsMonodromy_charpoly_wdMat
import Theorems.hex_7f.hex_6f.Thm_GlobalTheory_WeilDeligne_IsMonodromy_wdOf_spec
import Theorems.hex_01.hex_8b.Thm_GlobalTheory_WeilDeligne_IsFrobSS_charpoly_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N : Matrix n n (Qbar l)} {φ : Weil h} {ι : Qbar l ≃+* ℂ}
  (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
namespace GlobalTheory.WeilDeligne
namespace IsMonodromy
theorem _root_.solution (ht : IsTameChar t) (hN : IsMonodromy t r N) (ι : Qbar l ≃+* ℂ)
    (g : Weil h) : (wdOf h hl ι r).charPol g =
      (r g : Matrix n n (Qbar l)).charpoly.map ι.toRingHom := by
  obtain ⟨a, ha, e⟩ := hN.wdOf_spec hl ht (deg_frob (h := h)) ι
  rw [e, WD.charPol_mk, ha.charpoly_eq, hN.rep_apply, charpoly_toEndC, hN.charpoly_wdMat hl ht]
end IsMonodromy
end GlobalTheory.WeilDeligne
