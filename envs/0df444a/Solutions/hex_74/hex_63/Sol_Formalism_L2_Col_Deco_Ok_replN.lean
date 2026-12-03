-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.replN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:00:40.967637+00:00
-- url     : https://prove2.me/submissions/096e28b9-1215-4ebc-ad2f-551a34883552

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) {N' : Submodule (𝓞 E) (Sp E n)}
    (hlat : Submodule.IsLattice E N') (huni : IsUnimodular (hStd E n) N')
    (hST : ∀ Q : ST, SameAt Q.1 d.N N') (hSG : ∀ w : SG, SameAt w.1 d.N N') :
    ({ N := N', f := d.f, be := d.be } : Deco E n ST SG).Ok := by
  have hat : ∀ Q : HeightOneSpectrum (𝓞 E),
      ({ N := N', f := d.f, be := d.be } : Deco E n ST SG).at Q = localization₂ Q.asIdeal N' := fun _ => rfl
  refine ⟨hlat, huni, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q x hx y hy
    rw [hat, (hST Q).localization_eq] at hx hy
    exact hd.f_add Q x hx y hy
  · intro Q a x hx
    rw [hat, (hST Q).localization_eq] at hx
    exact hd.f_smul Q a x hx
  · intro Q x hx
    rw [hat, (hST Q).localization_eq] at hx
    exact hd.f_off Q x hx
  · intro Q
    obtain ⟨a, ha, a', ha', h1, h2⟩ := hST Q
    obtain ⟨x, hx, hne⟩ := hd.f_ne Q
    refine ⟨a' • x, h2 x hx, ?_⟩
    change d.f Q (a' • x) ≠ 0
    rw [hd.f_smul Q a' x (le_locP _ _ hx)]
    exact mul_ne_zero (mk_ne_zero ha') hne
  · intro w x hx y hy
    rw [hat, (hSG w).localization_eq] at hx hy
    exact hd.be_add w x hx y hy
  · intro w a x hx
    rw [hat, (hSG w).localization_eq] at hx
    exact hd.be_smul w a x hx
  · intro w x hx
    rw [hat, (hSG w).localization_eq] at hx
    exact hd.be_off w x hx
  · intro w c
    obtain ⟨a, ha, a', ha', h1, h2⟩ := hSG w
    have := w.1.isMaximal
    obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv (mk_ne_zero ha')
    obtain ⟨x, hx, hc⟩ := hd.be_surj w (b • c)
    refine ⟨a' • x, h2 x hx, ?_⟩
    change d.be w (a' • x) = c
    rw [hd.be_smul w a' x (le_locP _ _ hx), hc, smul_smul, hb, one_smul]
  · intro w x hx h0
    have hsame := hSG w
    obtain ⟨a, ha, a', ha', h1, h2⟩ := hSG w
    replace hx : x ∈ N' := hx
    replace h0 : d.be w x = 0 := h0
    have hxl : x ∈ d.at w.1 := by
      rw [Deco.at, ← hsame.localization_eq]
      exact le_locP _ _ hx
    have h3 : a • x ∈ w.1.asIdeal • d.N := by
      apply hd.be_ker w _ (h1 x hx)
      rw [hd.be_smul w a x hxl, h0, smul_zero]
    have h4 : a' • (a • x) ∈ w.1.asIdeal • N' := by
      refine Submodule.smul_induction_on h3 (fun r hr y hy => ?_) (fun y z hy hz => ?_)
      · rw [smul_comm]
        exact Submodule.smul_mem_smul hr (h2 y hy)
      · rw [smul_add]
        exact Submodule.add_mem _ hy hz
    rw [← mul_smul] at h4
    exact mem_smul_of_loc hx (fun hm => (w.1.isPrime.mem_or_mem hm).elim ha' ha) h4
end Deco.Ok
end Formalism.L2.Col
