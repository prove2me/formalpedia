-- Prove2me | solution 1 for LateralTheory.E.KerLocPf.KerLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:46:52.86652+00:00
-- url     : https://prove2.me/submissions/89221f0b-8faa-46e6-acae-89cb2d4cc7ec

import Definitions.hex_03.hex_2e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent
import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory LateralTheory.E LateralTheory.E.KerLocPf
namespace LateralTheory.E.KerLocPf
theorem _root_.solution (hK : KillKer) (hP : PtsEt) (hT : TruncKer) : KerLoc := by
  intro hH q _ i n A Y φ hq P hpush het hlow hcok D d hD hpts Y' w φ' hpo
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨E, e, Y'', u, φ'', he, hs, hE, hpo', hxE⟩ :=
    hK hH q i n φ hq P hpush het hlow D d hD hpts Y' w φ' hpo x hx
  have hptsE : LocPts q i φ (d ≫ e) := hP hH q i φ d e hq hpts he
  have hpoE : IsPushout φ (d ≫ e) (w ≫ u) φ'' := hpo.paste_vert hpo'
  exact hT hH q i n φ hq P hpush het hlow D d hD Y' w φ' hpo E e Y'' u φ'' he hs hE hpo'
    (hcok D d hD hpts Y' w φ' hpo) (hcok E (d ≫ e) hE hptsE Y'' (w ≫ u) φ'' hpoE) x hx hxE
end LateralTheory.E.KerLocPf
