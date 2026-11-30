-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.difB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:18.452293+00:00
-- url     : https://prove2.me/submissions/ebfac0d4-be33-481f-82b6-72e7c5054804

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_1a.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_KaB
import Definitions.hex_89.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_DifB
import Theorems.hex_75.hex_8f.Thm_UpperTheory_V_Z_Kato_Sym_kaB
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.DifB := by
  classical
  intro Ω _ _ _ ε X m hm u v P Q hP hQ
  obtain ⟨-, -, l3, l4, -, l6, -⟩ := lgB Ω ε X m hm
  have K := kaB Ω ε X m hm
  have hu := hP.hu
  have hv := hP.hv
  have nz : ∀ (θ : Kb X) (w : X.K), w ≠ 0 → θ ^ m = io X w → θ ≠ 0 := by
    rintro θ w hw h rfl
    rw [zero_pow hm.ne'] at h
    exact hw ((map_eq_zero (io X)).1 h.symm)
  have self0 : ∀ a : Kb X, a ≠ 0 → lg X m a a = 0 := fun a ha => l3 a a 0 ha (by simp)
  refine ⟨fun g h hg hh => ?_, ?_, ?_, fun R hR h hh => ?_, fun h hh => ?_, fun σ hσ h hh => ?_,
    fun τ s hτ σ hσ h hh => ?_⟩
  · have e1 := hP.cob g h hg hh
    have e2 := hQ.cob g h hg hh
    rw [(K Q.a u hu.1 hQ.ha).2.1 P.a hP.ha g hg, (K Q.b v hv.1 hQ.hb).2.1 P.b hP.hb h hh] at e1
    simp only [dif]
    rw [(K Q.a u hu.1 hQ.ha).1 g h hg hh, (K Q.b v hv.1 hQ.hb).1 g h hg hh]
    linear_combination e1 - e2
  · obtain ⟨B1, h1⟩ := hP.lc
    obtain ⟨B2, h2⟩ := hQ.lc
    obtain ⟨B3, h3⟩ := (K Q.a u hu.1 hQ.ha).2.2.1
    obtain ⟨B4, h4⟩ := (K Q.b v hv.1 hQ.hb).2.2.1
    refine ⟨B1 ∪ B2 ∪ B3 ∪ B4, fun h h' hh hh' hB => ?_⟩
    simp only [dif]
    rw [h1 h h' hh hh' fun b hb => hB b (by simp [hb]), h2 h h' hh hh' fun b hb => hB b (by simp [hb]),
      h3 h h' hh hh' fun b hb => hB b (by simp [hb]), h4 h h' hh hh' fun b hb => hB b (by simp [hb])]
  · intro B h hB hh hi
    simp only [dif]
    rw [hP.unr B h hB hh hi, hQ.unr B h hB hh hi, (K Q.a u hu.1 hQ.ha).2.2.2.1 hu B h hB hh hi,
      (K Q.b v hv.1 hQ.hb).2.2.2.1 hv B h hB hh hi]
    ring
  · simp only [dif]
    rw [l4 P.a Q.a R.a (nz _ _ hu.1 hR.ha) (hP.ha.trans hQ.ha.symm) (hQ.ha.trans hR.ha.symm),
      l4 P.b Q.b R.b (nz _ _ hv.1 hR.hb) (hP.hb.trans hQ.hb.symm) (hQ.hb.trans hR.hb.symm),
      (K R.a u hu.1 hR.ha).2.1 Q.a hQ.ha h hh, (K R.b v hv.1 hR.hb).2.1 Q.b hQ.hb h hh]
    ring
  · simp only [dif]
    rw [self0 _ (nz _ _ hu.1 hP.ha), self0 _ (nz _ _ hv.1 hP.hb)]
    ring
  · have hk : InD X (σ⁻¹ * h * σ) := fun f => by
      have : (σ⁻¹ * h * σ) (io X f) = σ.symm (h (σ (io X f))) := rfl
      rw [this, hσ f, hh f, RingEquiv.symm_apply_eq, hσ f]
    have hm' : σ * (σ⁻¹ * h * σ) = h * σ := by group
    have e1 := hP.cob σ _ hσ hk
    have e2 := hP.cob h σ hh hσ
    have e3 := (K P.b v hv.1 hP.hb).1 σ _ hσ hk
    have e4 := (K P.b v hv.1 hP.hb).1 h σ hh hσ
    rw [hm'] at e1 e3
    have e5 : ka X m P.b (σ⁻¹ * h * σ) = ka X m P.b h := by linear_combination e4 - e3
    rw [e5] at e1
    change 1 ^ 2 * P.η (σ⁻¹ * h * σ) - P.η h + ka X m P.a h * ka X m P.b σ - ka X m P.a σ * ka X m P.b h = 0
    linear_combination e2 - e1
  · simp only [dif, Pt.mv]
    rw [((K Q.a u hu.1 hQ.ha).2.2.2.2.1 σ τ s hτ hσ h hh).2, ((K Q.b v hv.1 hQ.hb).2.2.2.2.1 σ τ s hτ hσ h hh).2,
      l6 σ τ s hτ hσ P.a Q.a (nz _ _ hu.1 hQ.ha) (hP.ha.trans hQ.ha.symm),
      l6 σ τ s hτ hσ P.b Q.b (nz _ _ hv.1 hQ.hb) (hP.hb.trans hQ.hb.symm)]
    ring
end UpperTheory.V.Z.Kato.Sym
