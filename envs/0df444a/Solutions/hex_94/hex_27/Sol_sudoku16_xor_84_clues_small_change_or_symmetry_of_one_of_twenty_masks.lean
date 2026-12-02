-- Prove2me | solution 1 for sudoku16_xor_84_clues_small_change_or_symmetry_of_one_of_twenty_masks
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T21:02:14.611468+00:00
-- url     : https://prove2.me/submissions/f76c3712-d139-4a49-a6f8-c4ed05f954b0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ba.hex_50.Thm_sudoku16_xor_avoiding_any_of_the_1504_short_changes_gives_an_alternative
import Theorems.hex_e6.hex_93.Thm_sudoku16_xor_84_cell_transversals_of_the_short_changes_have_twenty_orbit_representatives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
set_option maxHeartbeats 0
namespace XorResidualSymmetry
private abbrev Q := Fin 4
private abbrev Cell := Q × Q × Q × Q
private abbrev Pair := Q × Q
private def xor4 (a b : Q) : Q := ⟨(a.val ^^^ b.val)%4,Nat.mod_lt _ (by decide)⟩
private def grid : Cell → Pair := fun (a,b,c,d) => (xor4 a d,xor4 b c)
private def valid (o : Cell → Pair) : Prop :=
  (∀ a b c d c' d', o (a,b,c,d)=o (a,b,c',d') → c=c' ∧ d=d') ∧
  (∀ a b c d a' b', o (a,b,c,d)=o (a',b',c,d) → a=a' ∧ b=b') ∧
  (∀ a b c d b' d', o (a,b,c,d)=o (a,b',c,d') → b=b' ∧ d=d')
private def transpose : Cell ≃ Cell where
  toFun := fun (a,b,c,d) => (c,d,a,b)
  invFun := fun (a,b,c,d) => (c,d,a,b)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨a,b,c,d⟩; rfl
private theorem xorComm : ∀ a b : Q, xor4 a b=xor4 b a := by decide +kernel
private theorem trGrid (p : Cell) : Prod.swap (grid (transpose p))=grid p := by
  rcases p with ⟨a,b,c,d⟩
  exact Prod.ext (xorComm _ _) (xorComm _ _)
private theorem trValid {o : Cell → Pair} (ho : valid o) :
    valid (fun p => Prod.swap (o (transpose p))) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d cc dd eq
    exact ho.2.1 c d a b cc dd (Prod.swap_injective eq)
  · intro a b c d aa bb eq
    exact ho.1 c d a b aa bb (Prod.swap_injective eq)
  · intro a b c d bb dd eq
    obtain ⟨h₁,h₂⟩ := ho.2.2 c d a b dd bb (Prod.swap_injective eq)
    exact ⟨h₂,h₁⟩
private def coord (f g h j : Q ≃ Q) : Cell ≃ Cell :=
  f.prodCongr (g.prodCongr (h.prodCongr j))
private def swapIf (b : Bool) : Cell ≃ Cell := if b then transpose else Equiv.refl _
private def labelsIf (b : Bool) : Pair ≃ Pair := if b then Equiv.prodComm _ _ else Equiv.refl _
private theorem affineValid (f g h j : Q ≃ Q) (w : Pair ≃ Pair) {o : Cell → Pair}
    (ho : valid o) : valid (fun p => w (o (coord f g h j p))) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d cc dd eq
    obtain ⟨u,v⟩ := ho.1 (f a) (g b) (h c) (j d) (h cc) (j dd) (w.injective eq)
    exact ⟨h.injective u,j.injective v⟩
  · intro a b c d aa bb eq
    obtain ⟨u,v⟩ := ho.2.1 (f a) (g b) (h c) (j d) (f aa) (g bb) (w.injective eq)
    exact ⟨f.injective u,g.injective v⟩
  · intro a b c d bb dd eq
    obtain ⟨u,v⟩ := ho.2.2 (f a) (g b) (h c) (j d) (g bb) (j dd) (w.injective eq)
    exact ⟨g.injective u,j.injective v⟩
private theorem affineFixed (f g h j u v : Q ≃ Q)
    (uf : ∀ a d, u (xor4 a d)=xor4 (f a) (j d))
    (vf : ∀ b c, v (xor4 b c)=xor4 (g b) (h c)) (p : Cell) :
    (u.prodCongr v).symm (grid (coord f g h j p))=grid p := by
  rcases p with ⟨a,b,c,d⟩
  apply (u.prodCongr v).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (uf _ _).symm (vf _ _).symm

theorem _root_.solution :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let masks : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 84 →
      (∃ o, valid o ∧ o ≠ grid ∧
        (Finset.univ.filter (fun p => o p ≠ grid p)).card ≤ 16 ∧
        Disjoint s (Finset.univ.filter (fun p => o p ≠ grid p))) ∨
      ∃ m ∈ masks, ∃ e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ v : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4),
        (∀ p, v (grid (e p)) = grid p) ∧
        (∀ o, valid o → valid (fun p => v (o (e p)))) ∧
        ∀ p ∈ s, m.testBit (index (e p)) = true := by
  dsimp only
  intro s weight
  classical
  by_cases hits : ∀ m ∈ ([0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111] : List Nat), ∀ t : Cell,
      ∃ p ∈ s, m.testBit ((fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val) ((xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)))=true
  · right
    obtain ⟨m,hm,flip,f,g,h,j,u,v,uf,vf,contain⟩ := sudoku16_xor_84_cell_transversals_of_the_short_changes_have_twenty_orbit_representatives s weight hits
    refine ⟨m,hm,(coord f g h j).trans (swapIf flip),(labelsIf flip).trans (u.prodCongr v).symm,?_,?_,?_⟩
    · intro p
      cases flip
      · exact affineFixed f g h j u v uf vf p
      · exact (congrArg (u.prodCongr v).symm (trGrid (coord f g h j p))).trans (affineFixed f g h j u v uf vf p)
    · intro o ho
      cases flip
      · exact affineValid f g h j _ ho
      · exact affineValid f g h j (u.prodCongr v).symm (trValid ho)
    · intro p hp
      cases flip <;> exact contain p hp
  · left
    push Not at hits
    obtain ⟨m,hm,t,avoid⟩ := hits
    apply sudoku16_xor_avoiding_any_of_the_1504_short_changes_gives_an_alternative m hm t s
    intro p hp
    simpa [xor4] using avoid p hp
end XorResidualSymmetry
#print axioms solution
