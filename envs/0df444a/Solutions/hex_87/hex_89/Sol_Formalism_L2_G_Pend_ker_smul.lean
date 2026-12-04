-- Prove2me | solution 1 for Formalism.L2.G.Pend.ker_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:32.768567+00:00
-- url     : https://prove2.me/submissions/939faa1f-88a2-4971-b5e8-6c928eda47da

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_cf.hex_3a.Thm_Formalism_L2_G_Pend_pPart_map
import Theorems.hex_56.hex_6c.Thm_Formalism_L2_G_Pend_kapG_eq
import Theorems.hex_15.hex_1f.Thm_Formalism_L2_G_Pend_kapG_ne_zero
import Theorems.hex_7a.hex_ca.Thm_Formalism_L2_G_Pend_chiN_smul
import Theorems.hex_67.hex_a3.Thm_Formalism_L2_G_Pend_delF_C_mul
import Theorems.hex_63.hex_bc.Thm_Formalism_L2_G_Pend_eSX_smul
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
namespace Formalism.L2.G.Pend
theorem _root_.solution (hp0 : (p : Kc) ≠ 0) {Gd : ∀ j, (X.Pj j).Xsp → Prop} (hD : DelEquivOn X Kc Gd) (hG : GeoLaw X Kc Th0) (hK : KapStab X Kc) (j : ℕ)
    (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) (γ : (X.Lv.lev j c).Γ) (G : (X.Pj j).Xsp)
    (hL : (X.Pj j).IsLatTup L) (hGood : Gd j G) (t : X.G.Kf) :
    (eSX X j (c, (X.Lv.lev j c).smul γ L) * t) •
        delF X Kc j ((((X.Lv.lev j c).χ γ : X.G.Oˣ) : X.G.O) • (X.Lv.lev j c).actX γ G)
          (thFN X Kc hfin Th0 j (c, (X.Lv.lev j c).smul γ L) La') =
      (eSX X j (c, L) * t) • delF X Kc j G (thFN X Kc hfin Th0 j (c, L) La') := by
  have hpK : (p : X.G.Kf) ≠ 0 := fun h => hp0 (by rw [← map_natCast (algebraMap X.G.Kf Kc), h, map_zero])
  have e1 : ((((X.Lv.lev j c).χ γ : X.G.Oˣ) : X.G.O) • (X.Lv.lev j c).actX γ G) =
      (algebraMap X.G.O X.G.Kf (((X.Lv.lev j c).χ γ : X.G.Oˣ) : X.G.O)) •
        (X.Pj j).natAct (fun v => (X.Lv.lev j c).act v γ) G := (algebraMap_smul X.G.Kf _ _).symm
  have e2 := hD j (fun v => (X.Lv.lev j c).act v γ) G (Th0 j (c, L) La') hGood
  have e3 : SA X Kc j (glAt X j fun v => (X.Lv.lev j c).act v γ) (Th0 j (c, L) La') =
      Th0 j (c, (X.Lv.lev j c).smul γ L) La' := (hG j c L La' γ hL).symm
  rw [e3] at e2
  unfold thFN
  rw [delF_C_mul, delF_C_mul, e1, map_smul, LinearMap.smul_apply, e2, chiN_smul X Kc hp0 hfin hK j c γ L hL,
    eSX_smul X hpK j c γ L hL]
  rw [← algebraMap_smul Kc (eSX X j (c, L) * pP X X.G.Kf j (gamAt X j c γ) * t),
    ← algebraMap_smul Kc (algebraMap X.G.O X.G.Kf (((X.Lv.lev j c).χ γ : X.G.Oˣ) : X.G.O)),
    ← algebraMap_smul Kc (eSX X j (c, L) * t), smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hk := kapG_ne_zero X Kc hp0 j c γ
  have hk' := kapG_eq X Kc j c γ
  rw [map_mul, map_mul, map_mul, pPart_map]
  show _ * ((kapG X Kc j c γ)⁻¹ * _) * chiC X Kc j c γ * cA X Kc j (gamAt X j c γ) = _
  field_simp
  rw [hk']
  ring
end Formalism.L2.G.Pend
