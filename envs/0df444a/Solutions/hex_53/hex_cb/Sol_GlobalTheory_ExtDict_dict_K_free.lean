-- Prove2me | solution 1 for GlobalTheory.ExtDict.dict_K_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:55:55.773463+00:00
-- url     : https://prove2.me/submissions/4bbde3c3-38b7-43a8-8660-7208d73a2544

import Mathlib
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Definitions.hex_d2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DictKFree
import Theorems.hex_71.hex_c2.Thm_GlobalTheory_ExtDict_DelF_eq_one
import Theorems.hex_19.hex_01.Thm_GlobalTheory_ExtDict_algebraMap_RW_injective
import Theorems.hex_cc.hex_dc.Thm_GlobalTheory_ExtDict_dense_DelF_gamK
import Theorems.hex_77.hex_87.Thm_GlobalTheory_ExtDict_dict_of_dense
import Theorems.hex_10.hex_f6.Thm_GlobalTheory_ExtDict_localGalois_le_cyclotomicLevelTwo_of_sqrt_neg_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
namespace GlobalTheory.ExtDict
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; (ell S = 2 → ∃ i : S.K, i ^ 2 = -1) → ∀ (T Yt Z : LocLat S.G S.Qp S.LL S.O) (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L), IsSESLat (Qp := S.Qp) ι π → ∀ (yt : ↥Yt.L.T) (z : ↥Z.L.T) (e : S.W.DD Yt), (z : Z.V) = π.f yt → E.jD Z (S.W.map π e) = (1 : S.RW) ⊗ₜ[S.O] z → (∀ δ ∈ S.W.DelF, S.W.γD Yt δ e = e) → ∀ pr : ↥(S.W.wachCocyclesDelta T), S.W.map ι (pr : S.W.DD T × S.W.DD T).1 = S.W.φD Yt e - e → S.W.map ι (pr : S.W.DD T × S.W.DD T).2 = S.W.γD Yt S.W.gamK e - e → ∀ c : ↥(latticeCocycles T.L), (∀ g : S.G, ι.f ((c : S.G → T.V) g) = Yt.ρ g yt - yt) → S.W.clK T pr = Submodule.Quotient.mk c := by
  intro D HW F l _ K s LL h S E hi T Yt Z ι π hs yt z e hz he hδ pr h1 h2 c hc
  have hp : ell S = l := (D.loc l).PD_p K
  have hG : l = 2 → GK K ≤ Gj K 2 := fun hl => by
    obtain ⟨i, hi⟩ := hi (hp.trans hl)
    exact localGalois_le_cyclotomicLevelTwo_of_sqrt_neg_one K hl i hi
  haveI : IsTopologicalRing S.LL := inferInstanceAs (IsTopologicalRing ↥LL.1.toSubring)
  haveI : T2Space S.LL := inferInstanceAs (T2Space ↥LL.1)
  exact dict_of_dense S E (algebraMap_RW_injective LL)
    (fun hl => DelF_eq_one (D.loc l) S.W (D.locA l) hG (hp.symm.trans hl))
    (dense_DelF_gamK (D.loc l) S.W (D.locA l) hG) T Yt Z ι π hs yt z e hz he hδ pr h1 h2 c hc
end GlobalTheory.ExtDict
