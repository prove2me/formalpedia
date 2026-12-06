-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.dn_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:51.819065+00:00
-- url     : https://prove2.me/submissions/e7587fbd-3756-4ac3-bd38-d06f07b7926c

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_52.hex_9d.Thm_GlobalTheory_LvT_Pts_toO_smul
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_LvT_Pts_mem_of_f_ne
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_LvT_Pts_TAt_ne
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_LvT_Pts_TAt_move
import Theorems.hex_a6.hex_a9.Thm_GlobalTheory_LvT_Pts_mem_pair_ker
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution (h : TAt T ST) {d : Deco E n ST ∅} (hd : d.Ok) (P : ST) (p₀ : LocF.PP (locF (h.unif P)) n)
    (hp : (p₀.1.L : Set (Sp E n)) = (pair (h.unif P) d hd).ker) : (d.dn P p₀.1.f).Ok := by
  have hL : ∀ x, x ∈ localization₂ P.1.asIdeal (d.dnN P) ↔ x ∈ p₀.1.L := fun x => by
    rw [← mem_pair_ker (h.unif P) (h.ne P) hd, ← hp]; rfl
  have hs : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.1.asIdeal (d.dnN P),
      p₀.1.f (a • x) = Ideal.Quotient.mk P.1.asIdeal a * p₀.1.f x := fun a x hx => by
    rw [← toO_smul P.1, ← resP_toO]
    exact p₀.2.smul _ _ ((hL x).1 hx)
  refine hd.dn P (h.move P) (fun x hx y hy => p₀.2.add x ((hL x).1 hx) y ((hL y).1 hy)) hs
    (fun x hx => p₀.2.off x fun h' => hx ((hL x).2 h')) ?_
  obtain ⟨x, hx⟩ := p₀.2.ne
  have hx' := (hL x).2 (mem_of_f_ne p₀ hx)
  obtain ⟨s, hs', hx''⟩ := (memLoc _ _ _).1 hx'
  exact ⟨_, hx'', by rw [hs s x hx']; exact mul_ne_zero (mk_ne_zero hs') hx⟩
end GlobalTheory.LvT.Pts
