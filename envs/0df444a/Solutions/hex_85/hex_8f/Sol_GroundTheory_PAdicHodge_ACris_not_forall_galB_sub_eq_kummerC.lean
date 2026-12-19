-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.not_forall_galB_sub_eq_kummerC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:14:59.750539+00:00
-- url     : https://prove2.me/submissions/85d48ec2-9006-4a29-8655-70ab458ba113

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_08.hex_63.Thm_GroundTheory_PAdicHodge_ACris_map_sub_sum_eq_of_eq
import Theorems.hex_d8.hex_11.Thm_GroundTheory_PAdicHodge_ACris_exists_phiB_eq_of_galB_sub_eq
import Theorems.hex_5e.hex_7a.Thm_GroundTheory_PAdicHodge_ACris_exists_iotaB_eq_uBdR_add
import Theorems.hex_7c.hex_18.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_mul_periodTCris
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_PAdicHodge_ACris_exists_iotaB_sub_sum_eq
import Theorems.hex_86.hex_37.Thm_GroundTheory_PAdicHodge_ACris_eq_sum_kummerCocycle_of_sub_sum_eq
import Theorems.hex_dc.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_phiB_logTeichB
import Theorems.hex_1c.hex_48.Thm_GroundTheory_PAdicHodge_false_of_kummerC_eq
import Theorems.hex_c8.hex_65.Thm_GroundTheory_PAdicHodge_mem_span_thetaLogSet
import Theorems.hex_3d.hex_9d.Thm_GroundTheory_PAdicHodge_norm_eq_one_of_sub_one_mem
import Theorems.hex_9c.hex_c5.Thm_P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    (u : BCris hε) :
    ¬ ∀ σ : Gal(PadicAlgCl p/K), galB hε σ u - u =
      algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε := by
  intro hu
  obtain ⟨y, hφy, hy⟩ := exists_phiB_eq_of_galB_sub_eq hε hζ (fun σ => (kummerC hε hζ σ : ℚ_[p])) hu
  obtain ⟨k, hk⟩ := exists_iotaB_eq_uBdR_add hε hζ hy
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 (mem_span_thetaLogSet (K := K) k.2)
  choose x hx hrest using fun i => (g i).2.2
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hrest i).1
  have hfix : ∀ i, ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]) = ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]) :=
    fun i => (hrest i).2.1
  have hθ : ∀ i, ((theta ℂ_[p] p (logTeich (hx i)) : 𝒪) : ℂ_[p]) =
      ((g i : PadicAlgCl p) : ℂ_[p]) := fun i => (hrest i).2.2
  have hφy' : phiB hε (y - ∑ i, algebraMap ℚ_[p] (BCris hε) (f i) * logTeichB hε (hx i)) =
      (p : BCris hε) * (y - ∑ i, algebraMap ℚ_[p] (BCris hε) (f i) * logTeichB hε (hx i)) := by
    exact map_sub_sum_eq_of_eq (phiB hε) (fun i => algebraMap ℚ_[p] (BCris hε) (f i))
      (fun i => logTeichB hε (hx i)) (fun i => phiB_algebraMap_padic' hε (f i))
      (fun i => phiB_logTeichB hε (hx i)) hφy
  obtain ⟨b, hιb, hθb⟩ := exists_iotaB_sub_sum_eq hε hζ hk f (fun i => (g i : PadicAlgCl p)) hfg x hx hθ
  obtain ⟨l, hl⟩ := exists_eq_mul_periodTCris hε hζ hφy' hιb hθb
  exact false_of_kummerC_eq hε hζ f l x hx0 hfix (fun i => norm_eq_one_of_sub_one_mem (hx i))
    (eq_sum_kummerCocycle_of_sub_sum_eq hε hζ _ hy f x hx0 hfix hx l hl)
end GroundTheory.PAdicHodge.ACris
