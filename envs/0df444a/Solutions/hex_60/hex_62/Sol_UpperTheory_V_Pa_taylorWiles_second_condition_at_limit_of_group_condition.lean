-- Prove2me | solution 1 for UpperTheory.V.Pa.taylorWiles_second_condition_at_limit_of_group_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:46:16.719079+00:00
-- url     : https://prove2.me/submissions/3f5744cb-a622-494b-9d6c-e73caa842565

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_6f.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_LcOfAdic
import Definitions.hex_5b.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_RhoHom
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_dc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_TaylorWilesSecondConditionAtLimitOfGroupConditio
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
import Theorems.hex_32.hex_e5.Thm_P2M_UpperTheory_V_Pa_Lim__o0_surj_9374d09792d7
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_00.hex_81.Thm_UpperTheory_V_Pa_am_fin
import Theorems.hex_7f.hex_cd.Thm_UpperTheory_V_Pa_rho_hom
import Theorems.hex_48.hex_65.Thm_UpperTheory_V_Pa_t1
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (x : NP G0.frame n) (k : Kap x), T.B2 k → SecondSelmerSpanBoundAtAllLevels Λ.h k := by
  intro l _ L G0 T Λ n x k hB
  obtain ⟨C, hC⟩ := hB
  refine ⟨C, fun m z hz => ?_⟩
  obtain ⟨hfin, -, hn1, hn2, -, -⟩ := am_fin l G0.frame n x m k.g
  obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩, hlc, -⟩ := rho_hom l G0.frame n x k (x.Am m)
  obtain ⟨c1, c2⟩ := hlc hn1
  have E1 := t1 l L G0 T Λ n x.A (x.Am m) x.t (x.ρX (x.Am m)) (x.wX (x.Am m)) (x.wiX (x.Am m))
    (Ev x.A (x.Am m) n x.a) hn1 a1 a2 c1
  have E2 := t1 l L G0 T Λ n x.A (DD (x.Am m) k.g) x.t (k.ρ1 (x.Am m)) (k.w1 (x.Am m)) (k.wi1 (x.Am m))
    (W2 n x.A (x.Am m) k.g x.a) hn2 b1 b2 c2
  obtain ⟨N, ⟨⟨-, h1, -⟩, ⟨-, -, h2⟩⟩, h3⟩ := ((E1.and E2).and ((hC m).filter_mono Λ.U_le)).exists
  choose zN hzN hrel using fun i j => h1 (z i j) (hz i j)
  obtain ⟨c, hc, ΨN, hΨN, hΨ⟩ := h3 zN hzN
  obtain ⟨Ψ, hΨm, hr⟩ := h2 ΨN hΨN
  refine ⟨c, hc, Ψ, hΨm, fun j γ a b => ?_⟩
  obtain ⟨g, rfl⟩ := Λ.πo0_surj γ
  rw [← hr g, hΨ]
  simp only [hrel _ _ g]
end UpperTheory.V.Pa
