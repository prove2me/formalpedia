-- Prove2me | solution 1 for Formalism.L2.G.Cmp.jdI_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:01:48.903245+00:00
-- url     : https://prove2.me/submissions/a16e15f3-d713-4cb4-9b11-192df54bc4e7

import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_88.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_HRatInvOfTriv
import Theorems.hex_d4.hex_e2.Thm_Formalism_L2_G_Cmp_chiAct_mul
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_mul
import Theorems.hex_a6.hex_0b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (i : G.comp) (L0 : G.P.Tup) (γ : (G.lev i).Γ) (ξ : G.P.Xsp) (hξ : InvAt G i L0 ξ) :
    delta G i L0 ξ i ((G.lev i).smul γ L0) = ((G.lev i).χ γ : G.O) • (G.lev i).actX γ ξ := by
  classical
  unfold Formalism.MainNotions.G.LatticeSystems.delta
  have hex : ∃ γ' : (G.lev i).Γ, (G.lev i).smul γ L0 = (G.lev i).smul γ' L0 := ⟨γ, rfl⟩
  rw [dif_pos hex, if_pos rfl]
  have hspec : (G.lev i).smul γ L0 = (G.lev i).smul hex.choose L0 := hex.choose_spec
  have hstab : (G.lev i).smul (γ⁻¹ * hex.choose) L0 = L0 := by
    rw [Formalism.MainNotions.G.LatticeSystems.jd_smul_mul, ← hspec, ← Formalism.MainNotions.G.LatticeSystems.jd_smul_mul, inv_mul_cancel,
      Formalism.MainNotions.G.LatticeSystems.jd_smul_one]
  have h1 := hξ (γ⁻¹ * hex.choose) hstab
  calc ((G.lev i).χ hex.choose : G.O) • (G.lev i).actX hex.choose ξ
      = ((G.lev i).χ (γ * (γ⁻¹ * hex.choose)) : G.O) • (G.lev i).actX (γ * (γ⁻¹ * hex.choose)) ξ := by
        rw [mul_inv_cancel_left]
    _ = ((G.lev i).χ γ : G.O) • (G.lev i).actX γ (((G.lev i).χ (γ⁻¹ * hex.choose) : G.O) •
          (G.lev i).actX (γ⁻¹ * hex.choose) ξ) := chiAct_mul G i _ _ ξ
    _ = ((G.lev i).χ γ : G.O) • (G.lev i).actX γ ξ := by rw [h1]
end Formalism.L2.G.Cmp
