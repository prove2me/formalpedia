-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_00_row1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:09:57.313845+00:00
-- url     : https://prove2.me/submissions/0fcb022b-26c6-41d6-ac95-2d5f6f1f5812

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00

set_option Elab.async false

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p473_supportWords : Array ℕ := #[402805471515801652657460497863897459250389697915387376180341491995253327783054449724838377189420626495227677063742981185141096017460825778239484368179928722966633525722082969273386269093927725774175064250855201824535859672796959786314777233362658077927307908542939972434202798041158415726073525490797353847509169395182637270778242253241148179846714810518347011930307691287143985501581041470781783429240486420428351,
  1072825217744443028022976119600106755170371413775012501357500450300278290271298167133632170186761872690819670816824540542159764071033547730652230287722692285532971009974071936514970565645550009241726042109017911528806129385590529329487143059434171402244517029653816642915570680063676837495962713648901377391627774872410167520515246999728879954923736289298937236230046701811238594491329855344620479586348069802326104]

private def p473_model : ClippedChartReplay 64 32 9 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p473_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p473_tree : ScopedClippedTree 32 9 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088361212021606866492275305964036932506633980233026233225864623589384542003010154997786306579093925816957847221816517848469959210826888958449896470664739036397389100066555000263063919952260293718774535848280487339397655038487149700653849451573378 (-27789633534132848833/7812500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088577766209087084816083247328098021453963812930184767999853058309625563101112276765301395891735334194907618777222844471891697057856394865844548303882751406485675072383600514930142535218235841569653190756799225183128662916803489201025438406971522 (-355732256912987755519/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088571749367938735630334819706102367582393258441019848498157578388951806481107380938512424741587608464922288740189358135565173782322947627747117061625918968640188049205836263591395523277075708043265152036947241334839889375780089691080598255173891 (-222332220035111553/62500000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085768526519128330454382295902059030269329473546360167004244185219461320415595870638271035509425427007490055381946162548829566882860980023802095085844696442649511054524171307839299419742328047816594010568013528871603527400372058047617467136848002 (-444260865853233206157/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067761084698371708290061687125989597237033476494677721845867854772586305177201503842009634522711925017351453617111352778378222944023245334127682334571715764379321457881019009815779025473725707220747664095729490456021661789628934947264856523145346 (-441668313541023593/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3071077848846238954402372348820435915968805511231327085798662752168743536101610179317201773710102604401877214354471523608085165289618816922463191283267336279154494315917020155928304464438021101133046673575280200130397573359794542410956687515975936 (-442145829171773692343/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066846915547782551996056153068598611706051286342085488116631664480191411660248580864558213702141759154219878212840290147402420988961532945960476003256582117939587322327983936674975817337621283397362368889043902572551738699179219952435619153649794 (-176614681418846451/50000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086890732510637080117860349303089227633496774283505018207826873494857469485405391093290839180761147865662978590835880110531268768602817712585333858599401735353031082231144591797794419059308506233344885872658922609497844851648737960878623944695938 (-444422432704548470241/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087895675217079444345794239256168138426427240593368641217517482593322629694427500418853265028209609066939792421253142069043247655521825044570499815547910934585187233282134890033845425154377354270457081219393341493598789697924686238580289145790726 (-222283555689078217779/62500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073066662291639140085577369084101114949489461771879186670373388260751896976149835496460507162314221657601432447659315706752956916540480040712976841084939963951881468373778329795178962700020276073419395198291720997619002713667028394280527233679624 (-442432164125751867/125000000000000000:ℚ) true)))

private theorem p473_cap_checked : ∀ j,ClippedCapPowers.Valid (p473_model.capPower j) (p473_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p473_support_checked : ∀ j,((p473_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p473_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p473_packedTree0 : ScopedClippedTree 32 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088361212021606866492275305964036932506633980233026233225864623589384542003010154997786306579093925816957847221816517848469959210826888958449896470664739036397389100066555000263063919952260293718774535848280487339397655038487149700653849451573378 (-27789633534132848833/7812500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088577766209087084816083247328098021453963812930184767999853058309625563101112276765301395891735334194907618777222844471891697057856394865844548303882751406485675072383600514930142535218235841569653190756799225183128662916803489201025438406971522 (-355732256912987755519/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088571749367938735630334819706102367582393258441019848498157578388951806481107380938512424741587608464922288740189358135565173782322947627747117061625918968640188049205836263591395523277075708043265152036947241334839889375780089691080598255173891 (-222332220035111553/62500000000000000:ℚ) true)))

private theorem p473_packedTree0OK : p473_packedTree0.check p473_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p473_packedTree1 : ScopedClippedTree 32 9 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085768526519128330454382295902059030269329473546360167004244185219461320415595870638271035509425427007490055381946162548829566882860980023802095085844696442649511054524171307839299419742328047816594010568013528871603527400372058047617467136848002 (-444260865853233206157/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067761084698371708290061687125989597237033476494677721845867854772586305177201503842009634522711925017351453617111352778378222944023245334127682334571715764379321457881019009815779025473725707220747664095729490456021661789628934947264856523145346 (-441668313541023593/125000000000000000:ℚ) true))

private theorem p473_packedTree1OK : p473_packedTree1.check p473_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p473_packedTree2 : ScopedClippedTree 32 9 :=
  .split 0 true p473_packedTree0 p473_packedTree1

private theorem p473_packedTree2OK : p473_packedTree2.check p473_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree0OK,p473_packedTree1OK⟩

private def p473_packedTree3 : ScopedClippedTree 32 9 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3071077848846238954402372348820435915968805511231327085798662752168743536101610179317201773710102604401877214354471523608085165289618816922463191283267336279154494315917020155928304464438021101133046673575280200130397573359794542410956687515975936 (-442145829171773692343/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066846915547782551996056153068598611706051286342085488116631664480191411660248580864558213702141759154219878212840290147402420988961532945960476003256582117939587322327983936674975817337621283397362368889043902572551738699179219952435619153649794 (-176614681418846451/50000000000000000:ℚ) true))

private theorem p473_packedTree3OK : p473_packedTree3.check p473_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p473_packedTree4 : ScopedClippedTree 32 9 :=
  .split 2 true p473_packedTree2 p473_packedTree3

private theorem p473_packedTree4OK : p473_packedTree4.check p473_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree2OK,p473_packedTree3OK⟩

private def p473_packedTree5 : ScopedClippedTree 32 9 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086890732510637080117860349303089227633496774283505018207826873494857469485405391093290839180761147865662978590835880110531268768602817712585333858599401735353031082231144591797794419059308506233344885872658922609497844851648737960878623944695938 (-444422432704548470241/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087895675217079444345794239256168138426427240593368641217517482593322629694427500418853265028209609066939792421253142069043247655521825044570499815547910934585187233282134890033845425154377354270457081219393341493598789697924686238580289145790726 (-222283555689078217779/62500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073066662291639140085577369084101114949489461771879186670373388260751896976149835496460507162314221657601432447659315706752956916540480040712976841084939963951881468373778329795178962700020276073419395198291720997619002713667028394280527233679624 (-442432164125751867/125000000000000000:ℚ) true))

private theorem p473_packedTree5OK : p473_packedTree5.check p473_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p473_packedTree6 : ScopedClippedTree 32 9 :=
  .split 1 true p473_packedTree4 p473_packedTree5

private theorem p473_packedTree6OK : p473_packedTree6.check p473_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree4OK,p473_packedTree5OK⟩

private theorem p473_tree_checked : p473_tree.check p473_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p473_tree=p473_packedTree6 from rfl]
  exact p473_packedTree6OK

private theorem p473_numeric300PositiveNoncyclic3d1To301d100Off10MinTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p473_model.core.parameters p X p473_model.core.orders p473_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p473_model.core.signs i (p473_model.core.orders i 0))
    (bank : p473_tree.BanksSound p473_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p473_model.core.orders p473_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p473_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p473_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p473_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p473_cap_checked,fun j => Fin.elim0 j⟩ ranges p473_tree bank p473_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off10MinTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p473_model.core.parameters.k:ℝ) (p473_model.core.parameters.A:ℝ)
      (p473_model.core.parameters.d:ℝ) (pairOrbitRow P) p473_model.core.orders p473_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p473_model.core.orders p473_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p473_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p473_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p473_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p473_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p473_model.core.parameters.firstTail:ℝ)+(p473_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p473_model.core.signs i (p473_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p473_numeric300PositiveNoncyclic3d1To301d100Off10MinTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off10MinCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off10MinTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p475_supportWords : Array ℕ := #[390070872646331442341205217519688730419325936391480286016616361545547338835841874851160110389147314938136157860873840673622499327114054332966202642488856533338339208846850462440384449920050053648719371223594612618597825045328731338451113268999713740535423757676096821487913850293153681516078005288723055610215596868783079687045824441010133235844973866046700678004159249720288705713290807531399757796977001064709562,
  5651423294982264452207559604554938146376019438600329780600007952258558812779623802594593635879471919187268208433952083916705745969440749508058125781748171146857343780163837468164012066255304010615168947320532835047705947891761699202491449811368813627953198994081558741487939389365802431086453576167945965071837717645634206989076877432278863428114464013384730652335163680319133255122175394]

private def p475_model : ClippedChartReplay 64 31 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p475_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p475_tree : ScopedClippedTree 31 8 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089249777038650845524619839821552162938989597486867778297956697221556844089379511214373289488541392466694759481724747157261041819115350339204018123590190572936151053202951200747649286938014838263141754344165842175077121163110546079723067712340224 (-88952412490709841/25000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3077448537557433581500482639044453491300998775596539630765142246281572571286158998786367613910560528604756962554185276237682210591771606833378719613350797436564379183477814385612295336956341931806761129331031161987798783160131178104477919438831873 (-443063027935909449/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076571146673950909833790913629460994944619935725417973040054923182691710630556753112619355966293413657015878722515253127392681815742641122032872142646942286335630516724069228182600041523531966115950926999035726465977656646945940592559997014212736 (-885873416488824077/250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089767069095826002284766355805868251737393399563947915543922831434301245799122909763647184613201094604210750956361503254166968965642565589809465104861950188559700172247636338147494848693465813817541330051662527441133543594307680344686004926836866 (-889673086810381878039/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089180309872664284326417365606281054923513096784448518967726704510639892805220948779440235959641192457941783627987562503630037001017564030566757235318670444106853894687596546636396174792251422804620818247631118014301805834175233028311027978264706 (-889504120877739567/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086799776626263402821356370714906441482686937590435321849039993848604508523157311489983069812925790611436627953533461025552594181642389997327140848922887509266818687612072289870004455867374060709618500485281232557161249396708383691326174471782656 (-111102334210016993751/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083426646918893015996174853317971525077028421892004738166889390270407095480001608605721297143928941450157217744355882596085256263832565358300956562864824916288263894938827844431516594943983792714497733665852955778235386788196011109557977058865282 (-443923698940867877/125000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3071455841914402712962271863993882894497052337609491194688404656923867678892948098219621351650606696454398237002604846865447842987393420570664241393851310615642709804204321684718530326536578439570228912966645143987048202847741226771737843069714561 (-442200254808392079/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073838875666216239967288905716391062682093871219897325406888934859217438023931412389146549795629722659484054888939292776774619362697337347343313552609230428027990702454785937592216047771083046433426250063399294331644453864268828078119566235795718 (-885086692622635521/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078164515607164095806524177970897451023743044897302360762188096748237990716707080317071827689476474266076056926870623841067430843886405278965503026065438447519737807341889245888311615965163984712778939413385257564207788763068508112972200805269767 (-27697881620518029/7812500000000000:ℚ) true)))

private theorem p475_cap_checked : ∀ j,ClippedCapPowers.Valid (p475_model.capPower j) (p475_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p475_support_checked : ∀ j,((p475_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 31,((p475_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p475_packedTree0 : ScopedClippedTree 31 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089249777038650845524619839821552162938989597486867778297956697221556844089379511214373289488541392466694759481724747157261041819115350339204018123590190572936151053202951200747649286938014838263141754344165842175077121163110546079723067712340224 (-88952412490709841/25000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3077448537557433581500482639044453491300998775596539630765142246281572571286158998786367613910560528604756962554185276237682210591771606833378719613350797436564379183477814385612295336956341931806761129331031161987798783160131178104477919438831873 (-443063027935909449/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076571146673950909833790913629460994944619935725417973040054923182691710630556753112619355966293413657015878722515253127392681815742641122032872142646942286335630516724069228182600041523531966115950926999035726465977656646945940592559997014212736 (-885873416488824077/250000000000000000:ℚ) true)))

private theorem p475_packedTree0OK : p475_packedTree0.check p475_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p475_packedTree1 : ScopedClippedTree 31 8 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089767069095826002284766355805868251737393399563947915543922831434301245799122909763647184613201094604210750956361503254166968965642565589809465104861950188559700172247636338147494848693465813817541330051662527441133543594307680344686004926836866 (-889673086810381878039/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089180309872664284326417365606281054923513096784448518967726704510639892805220948779440235959641192457941783627987562503630037001017564030566757235318670444106853894687596546636396174792251422804620818247631118014301805834175233028311027978264706 (-889504120877739567/250000000000000000:ℚ) true))

private theorem p475_packedTree1OK : p475_packedTree1.check p475_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p475_packedTree2 : ScopedClippedTree 31 8 :=
  .split 0 true p475_packedTree0 p475_packedTree1

private theorem p475_packedTree2OK : p475_packedTree2.check p475_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p475_packedTree0OK,p475_packedTree1OK⟩

private def p475_packedTree3 : ScopedClippedTree 31 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086799776626263402821356370714906441482686937590435321849039993848604508523157311489983069812925790611436627953533461025552594181642389997327140848922887509266818687612072289870004455867374060709618500485281232557161249396708383691326174471782656 (-111102334210016993751/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083426646918893015996174853317971525077028421892004738166889390270407095480001608605721297143928941450157217744355882596085256263832565358300956562864824916288263894938827844431516594943983792714497733665852955778235386788196011109557977058865282 (-443923698940867877/125000000000000000:ℚ) true))

private theorem p475_packedTree3OK : p475_packedTree3.check p475_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p475_packedTree4 : ScopedClippedTree 31 8 :=
  .split 2 true p475_packedTree2 p475_packedTree3

private theorem p475_packedTree4OK : p475_packedTree4.check p475_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p475_packedTree2OK,p475_packedTree3OK⟩

private def p475_packedTree5 : ScopedClippedTree 31 8 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3071455841914402712962271863993882894497052337609491194688404656923867678892948098219621351650606696454398237002604846865447842987393420570664241393851310615642709804204321684718530326536578439570228912966645143987048202847741226771737843069714561 (-442200254808392079/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073838875666216239967288905716391062682093871219897325406888934859217438023931412389146549795629722659484054888939292776774619362697337347343313552609230428027990702454785937592216047771083046433426250063399294331644453864268828078119566235795718 (-885086692622635521/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078164515607164095806524177970897451023743044897302360762188096748237990716707080317071827689476474266076056926870623841067430843886405278965503026065438447519737807341889245888311615965163984712778939413385257564207788763068508112972200805269767 (-27697881620518029/7812500000000000:ℚ) true))

private theorem p475_packedTree5OK : p475_packedTree5.check p475_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p475_packedTree6 : ScopedClippedTree 31 8 :=
  .split 1 true p475_packedTree4 p475_packedTree5

private theorem p475_packedTree6OK : p475_packedTree6.check p475_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p475_packedTree4OK,p475_packedTree5OK⟩

private theorem p475_tree_checked : p475_tree.check p475_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p475_tree=p475_packedTree6 from rfl]
  exact p475_packedTree6OK

private theorem p475_numeric300PositiveNoncyclic3d1To301d100Off10MaxTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p475_model.core.parameters p X p475_model.core.orders p475_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p475_model.core.signs i (p475_model.core.orders i 0))
    (bank : p475_tree.BanksSound p475_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p475_model.core.orders p475_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p475_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p475_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p475_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p475_cap_checked,fun j => Fin.elim0 j⟩ ranges p475_tree bank p475_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off10MaxTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p475_model.core.parameters.k:ℝ) (p475_model.core.parameters.A:ℝ)
      (p475_model.core.parameters.d:ℝ) (pairOrbitRow P) p475_model.core.orders p475_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p475_model.core.orders p475_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p475_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p475_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p475_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p475_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p475_model.core.parameters.firstTail:ℝ)+(p475_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p475_model.core.signs i (p475_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p475_numeric300PositiveNoncyclic3d1To301d100Off10MaxTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off10MaxCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off10MaxTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p477_supportWords : Array ℕ := #[944622381645112930208489821511785868195310157315815868159638000872040728771240066713767425193639657696157745998878889440362117899248371163742451345291207980968983801312325970339509385472637245074225910733560474178093573379500595409602352387268409642108150323485430227204336834003684224922943745793384494163601064609709137126147963414059104498887818389377100118293020802904525683682800812248631711447672165361137215,
  12201661037913517025210882189358829197099954232695068024354779777354899885741696997887388174411950307035244924417189747064959391407926705011594317464544618648778973969425491213840244654858697346880371813398389624479425787664743609456726912085995397382984925271714357061335674932118282529418684920648687816207636]

private def p477_model : ClippedChartReplay 64 28 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p477_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p477_tree : ScopedClippedTree 28 8 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088616237526733142537955139702219337084715398406350880645759527519881892946394847984902447652576503903065137128295560993191039590761572513565573029335835348968050193726968344626334396416706630030797975609106466659512007259399422015155013378646272 (-444670849383684178533/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085766026013715834689257082241737377136469395391329799868827570443225892453208004207234526559471784923084674044061451188250866508968469957728606902623521247506555502712828474072531417405604799320874812150769368072148902718115087819800986579239169 (-888521016279657057/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3061900134434252443685795972737924923297338048375173984138866417584713633725543093511922561238231402173938620957849039108111238102519617287034915699278526036363375984714941293718701512037688844766988200440143513855312276781108717433071660301762688 (-11020612751308641/3125000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065701084989513438550783853074540861067955776440731375781132799126281508052717098154367439216502553881419055131290866582565043529436661168912157776840439315699069624465627389840580597384743278619416618238395033884163818588295707326985216832422018 (-13792866858514384119/3906250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3055747432491763743281659221164857327992976903227144927165292222000729351956410511569700474131813744619542159214299923560814229590256076682667409526444323300588347718546813546805904872478384829522741940923748611406249334800326052168651599724114050 (-439938699319515819/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3055701850361851658618473813786327016367352390408693828018982898612657509134818309504444013423452375836389802069375541248502471240519259137672186192937671320691360181749139419149036666466590053762174337571350697583147204264081866080783600633274496 (-175972855162265019/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3011773648498255008267015233554772858300602954279504028538767602745894209743327308207639082640940822050898454383453823680465570863415890168474167756089997038437375665980942302344502320301305487110559791285159566144225097181205405247249363013640322 (-108401938671504953799/31250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3072229774386450546079393476694850642775515920048340853821349772318204280985248328716291501142626133207568037700929505854373215688745945535603216932282535819018843750972154330999698604089020513258148189790786249352158620950820346284393708018073861 (-884623348616129937/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3050455894194508945851228258256015259772721476525735344136026457000774725899207706783698834156277715940477809324892323587053334950672353522200021312350199106380874143039541406655782795019796009511785165514002021606713552886291941215433542434107520 (-878353759343697729/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3037151798866619198026075424248523045693348670600793722586258966341796114102841854119832830542553160146126413143811075078269931118438501149982847501444080401380175303600682716530354267417603591617706201119696335791894252594711078634699459089805575 (-109315366320938192361/31250000000000000000:ℚ) true)))

private theorem p477_cap_checked : ∀ j,ClippedCapPowers.Valid (p477_model.capPower j) (p477_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p477_support_checked : ∀ j,((p477_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 28,((p477_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p477_packedTree0 : ScopedClippedTree 28 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088616237526733142537955139702219337084715398406350880645759527519881892946394847984902447652576503903065137128295560993191039590761572513565573029335835348968050193726968344626334396416706630030797975609106466659512007259399422015155013378646272 (-444670849383684178533/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085766026013715834689257082241737377136469395391329799868827570443225892453208004207234526559471784923084674044061451188250866508968469957728606902623521247506555502712828474072531417405604799320874812150769368072148902718115087819800986579239169 (-888521016279657057/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3061900134434252443685795972737924923297338048375173984138866417584713633725543093511922561238231402173938620957849039108111238102519617287034915699278526036363375984714941293718701512037688844766988200440143513855312276781108717433071660301762688 (-11020612751308641/3125000000000000:ℚ) true)))

private theorem p477_packedTree0OK : p477_packedTree0.check p477_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p477_packedTree1 : ScopedClippedTree 28 8 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065701084989513438550783853074540861067955776440731375781132799126281508052717098154367439216502553881419055131290866582565043529436661168912157776840439315699069624465627389840580597384743278619416618238395033884163818588295707326985216832422018 (-13792866858514384119/3906250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3055747432491763743281659221164857327992976903227144927165292222000729351956410511569700474131813744619542159214299923560814229590256076682667409526444323300588347718546813546805904872478384829522741940923748611406249334800326052168651599724114050 (-439938699319515819/125000000000000000:ℚ) true))

private theorem p477_packedTree1OK : p477_packedTree1.check p477_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p477_packedTree2 : ScopedClippedTree 28 8 :=
  .split 0 true p477_packedTree0 p477_packedTree1

private theorem p477_packedTree2OK : p477_packedTree2.check p477_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p477_packedTree0OK,p477_packedTree1OK⟩

private def p477_packedTree3 : ScopedClippedTree 28 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3055701850361851658618473813786327016367352390408693828018982898612657509134818309504444013423452375836389802069375541248502471240519259137672186192937671320691360181749139419149036666466590053762174337571350697583147204264081866080783600633274496 (-175972855162265019/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3011773648498255008267015233554772858300602954279504028538767602745894209743327308207639082640940822050898454383453823680465570863415890168474167756089997038437375665980942302344502320301305487110559791285159566144225097181205405247249363013640322 (-108401938671504953799/31250000000000000000:ℚ) true))

private theorem p477_packedTree3OK : p477_packedTree3.check p477_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p477_packedTree4 : ScopedClippedTree 28 8 :=
  .split 2 true p477_packedTree2 p477_packedTree3

private theorem p477_packedTree4OK : p477_packedTree4.check p477_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p477_packedTree2OK,p477_packedTree3OK⟩

private def p477_packedTree5 : ScopedClippedTree 28 8 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3072229774386450546079393476694850642775515920048340853821349772318204280985248328716291501142626133207568037700929505854373215688745945535603216932282535819018843750972154330999698604089020513258148189790786249352158620950820346284393708018073861 (-884623348616129937/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3050455894194508945851228258256015259772721476525735344136026457000774725899207706783698834156277715940477809324892323587053334950672353522200021312350199106380874143039541406655782795019796009511785165514002021606713552886291941215433542434107520 (-878353759343697729/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3037151798866619198026075424248523045693348670600793722586258966341796114102841854119832830542553160146126413143811075078269931118438501149982847501444080401380175303600682716530354267417603591617706201119696335791894252594711078634699459089805575 (-109315366320938192361/31250000000000000000:ℚ) true))

private theorem p477_packedTree5OK : p477_packedTree5.check p477_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p477_packedTree6 : ScopedClippedTree 28 8 :=
  .split 1 true p477_packedTree4 p477_packedTree5

private theorem p477_packedTree6OK : p477_packedTree6.check p477_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p477_packedTree4OK,p477_packedTree5OK⟩

private theorem p477_tree_checked : p477_tree.check p477_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p477_tree=p477_packedTree6 from rfl]
  exact p477_packedTree6OK

private theorem p477_numeric300PositiveNoncyclic3d1To301d100Diag1MinTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p477_model.core.parameters p X p477_model.core.orders p477_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p477_model.core.signs i (p477_model.core.orders i 0))
    (bank : p477_tree.BanksSound p477_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p477_model.core.orders p477_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p477_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p477_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p477_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p477_cap_checked,fun j => Fin.elim0 j⟩ ranges p477_tree bank p477_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Diag1MinTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p477_model.core.parameters.k:ℝ) (p477_model.core.parameters.A:ℝ)
      (p477_model.core.parameters.d:ℝ) (pairOrbitRow P) p477_model.core.orders p477_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p477_model.core.orders p477_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p477_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p477_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p477_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p477_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p477_model.core.parameters.firstTail:ℝ)+(p477_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p477_model.core.signs i (p477_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p477_numeric300PositiveNoncyclic3d1To301d100Diag1MinTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Diag1MinCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Diag1MinTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p479_supportWords : Array ℕ := #[991627071762053874442930972469994732328810148517066523059612302400310964293905302258535691298851456450430749841722498474334607672852541155521613925787510109586757799388536189059054650392252946995223991651318080974394609275384424161575739803256844405549070083742150724593523337074708953581070607423929980833793871354186343147555476276305649946329958643892393564673291441591524599858776921018510517198462630939545994,
  58273746211840446594164436410622220465666180297853606883026470164805615692455533354009828576631522762396842522054499305733866224468014618857478244996858898112924785166233150860207057517959706574600919990365700585480652184759283478321]

private def p479_model : ClippedChartReplay 64 25 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p479_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p479_tree : ScopedClippedTree 25 8 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088190422292558035664467702455835351633499036634600826129795683689918103252051001901172917457232864222089396544327044811572393081082310993421240259751931614588448926949403944675043146307117430353638224767591692470057709463400658070989682793365760 (-111152387230220175717/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082406492804525393816949109278482793310321504679508684867044222208611481687672622975109671327538019789420878039939919105742507805745281645190484666594924422827366110955933336706355698314934880814496323400156309369036812544877736247328381789491329 (-221888411197639043/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088295026768973662851712730130824080087517112816127475420381029732599694200622014168654451746683689149103474625749442724453542182056227483218493266701742701306225532480439418570289324857642676923104246302344324232688242556887523686568328944288003 (-889249208798827163/250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088141167545321767958056452182990645611256846105755480182606898961293777227801840512230215081078136782505871189232020972336994702139646273527906212926646907966442139419399451202324811909310608960631921287142785768323767938755130714772528723525892 (-177840981294529077/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087053734207203467588691341064880604276659656487119236347242787658036991095395533181273495686159521539326393482825078786982214614277564535556407538607549425211733103229382085636240586899325846426092164151579040894478860473189039820725587602702466 (-55555736562842307/15625000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090266701333527610048213390695768004106522588496192042444509928198091273588560485592050500032267578178973184027995645292286630398096870444843407174117241374948896654920769456379234510423844873986087730338093531317702976759551105695182358978625793 (-222454230896757201/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086738592384455759093473252167158237037917483430665223790697752351085499120342988849157874045393337110960805118527485182958544241253379617036177443628614744616287478559231071152594664239571233961505561317503321379109598524295274933017999963435138 (-888801061409816831/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080910617535461767237681343818186484826121224837448980320726427896137062442640804469490954081199557977635514222951843560964902445993742871682608354812850890638421817590300070307462031625546026108706947771464208150932300051475258291683325724172417 (-887122942750466767/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088720451299177927215824063221946128370332536791226201575559254472951001433883742393078689161412102108255252206220713089147684581936517685179259091854002663164518356446602868025120572646005519034656890188076181398323948986515135240477933973668102 (-889371738227829127/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088765799006707498073884348453429760438193203268220839374469583136271618781634107936442382479679513107552578971958405547458448829833730609856871913358152206413850699797937835429775137954301533349021820960906826624939730431933470891468042816848135 (-444692381299931601/125000000000000000:ℚ) true)))

private theorem p479_cap_checked : ∀ j,ClippedCapPowers.Valid (p479_model.capPower j) (p479_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p479_support_checked : ∀ j,((p479_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 25,((p479_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p479_packedTree0 : ScopedClippedTree 25 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088190422292558035664467702455835351633499036634600826129795683689918103252051001901172917457232864222089396544327044811572393081082310993421240259751931614588448926949403944675043146307117430353638224767591692470057709463400658070989682793365760 (-111152387230220175717/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082406492804525393816949109278482793310321504679508684867044222208611481687672622975109671327538019789420878039939919105742507805745281645190484666594924422827366110955933336706355698314934880814496323400156309369036812544877736247328381789491329 (-221888411197639043/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088295026768973662851712730130824080087517112816127475420381029732599694200622014168654451746683689149103474625749442724453542182056227483218493266701742701306225532480439418570289324857642676923104246302344324232688242556887523686568328944288003 (-889249208798827163/250000000000000000:ℚ) true)))

private theorem p479_packedTree0OK : p479_packedTree0.check p479_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p479_packedTree1 : ScopedClippedTree 25 8 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088141167545321767958056452182990645611256846105755480182606898961293777227801840512230215081078136782505871189232020972336994702139646273527906212926646907966442139419399451202324811909310608960631921287142785768323767938755130714772528723525892 (-177840981294529077/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087053734207203467588691341064880604276659656487119236347242787658036991095395533181273495686159521539326393482825078786982214614277564535556407538607549425211733103229382085636240586899325846426092164151579040894478860473189039820725587602702466 (-55555736562842307/15625000000000000:ℚ) true))

private theorem p479_packedTree1OK : p479_packedTree1.check p479_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p479_packedTree2 : ScopedClippedTree 25 8 :=
  .split 0 true p479_packedTree0 p479_packedTree1

private theorem p479_packedTree2OK : p479_packedTree2.check p479_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree0OK,p479_packedTree1OK⟩

private def p479_packedTree3 : ScopedClippedTree 25 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090266701333527610048213390695768004106522588496192042444509928198091273588560485592050500032267578178973184027995645292286630398096870444843407174117241374948896654920769456379234510423844873986087730338093531317702976759551105695182358978625793 (-222454230896757201/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086738592384455759093473252167158237037917483430665223790697752351085499120342988849157874045393337110960805118527485182958544241253379617036177443628614744616287478559231071152594664239571233961505561317503321379109598524295274933017999963435138 (-888801061409816831/250000000000000000:ℚ) true))

private theorem p479_packedTree3OK : p479_packedTree3.check p479_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p479_packedTree4 : ScopedClippedTree 25 8 :=
  .split 2 true p479_packedTree2 p479_packedTree3

private theorem p479_packedTree4OK : p479_packedTree4.check p479_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree2OK,p479_packedTree3OK⟩

private def p479_packedTree5 : ScopedClippedTree 25 8 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080910617535461767237681343818186484826121224837448980320726427896137062442640804469490954081199557977635514222951843560964902445993742871682608354812850890638421817590300070307462031625546026108706947771464208150932300051475258291683325724172417 (-887122942750466767/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088720451299177927215824063221946128370332536791226201575559254472951001433883742393078689161412102108255252206220713089147684581936517685179259091854002663164518356446602868025120572646005519034656890188076181398323948986515135240477933973668102 (-889371738227829127/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088765799006707498073884348453429760438193203268220839374469583136271618781634107936442382479679513107552578971958405547458448829833730609856871913358152206413850699797937835429775137954301533349021820960906826624939730431933470891468042816848135 (-444692381299931601/125000000000000000:ℚ) true))

private theorem p479_packedTree5OK : p479_packedTree5.check p479_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p479_packedTree6 : ScopedClippedTree 25 8 :=
  .split 1 true p479_packedTree4 p479_packedTree5

private theorem p479_packedTree6OK : p479_packedTree6.check p479_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree4OK,p479_packedTree5OK⟩

private theorem p479_tree_checked : p479_tree.check p479_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p479_tree=p479_packedTree6 from rfl]
  exact p479_packedTree6OK

private theorem p479_numeric300PositiveNoncyclic3d1To301d100Diag1MaxTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p479_model.core.parameters p X p479_model.core.orders p479_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p479_model.core.signs i (p479_model.core.orders i 0))
    (bank : p479_tree.BanksSound p479_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p479_model.core.orders p479_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p479_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p479_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p479_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p479_cap_checked,fun j => Fin.elim0 j⟩ ranges p479_tree bank p479_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Diag1MaxTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p479_model.core.parameters.k:ℝ) (p479_model.core.parameters.A:ℝ)
      (p479_model.core.parameters.d:ℝ) (pairOrbitRow P) p479_model.core.orders p479_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p479_model.core.orders p479_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p479_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p479_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p479_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p479_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p479_model.core.parameters.firstTail:ℝ)+(p479_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p479_model.core.signs i (p479_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p479_numeric300PositiveNoncyclic3d1To301d100Diag1MaxTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Diag1MaxCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Diag1MaxTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p481_supportWords : Array ℕ := #[394103125953020598435310120136877959601547168856930491429455028691445051401367620466331888771952792338510715208314223851578000232692940668764409872680106751352454548158399297726084976688410707532894200529352300399289311290969344372635917816267511243291875685481469045403803146991021504426270934049489613007522742585970822974298746377235822693811568851234958168476395977162286602777505966463768195697839116434079565,
  4286459293718739406157743477515446597719064882465213727326244791482554161186561354131838060260814941110721737608816830828224638972023031374734121302414294906252040296705800637961508]

private def p481_model : ClippedChartReplay 64 23 9 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p481_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980657372841/5000000000000:ℚ),(11312456349/312500000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p481_tree : ScopedClippedTree 23 9 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088839459728646085627796837940605990197031433193177886904368187560763430036469518043269598568921763024753666951103106458443972086758452149681341129569243662854980810608507628260950868691390375251030915733812729988360166576917745663903485218779266 (-222351497573011147/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086452831500302452273190159147426261315022192156721272162628636535559823149886924635854026300689589445951934018368756554166355745362590481275118426374644287677970013896857212013876424278144519895443231353943672900501771345698661713388302095876226 (-222179697829438271/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085778606681571942451199956162084491393535606373160076839248030676174697948096926853096161262718394117370343327102731285357669049988721404033965528006071298943986208302006023259757299843994036339962128151121557960985805454180419898705398769946754 (-444262323668713311/125000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3041110255215925738450093814168266480354880993686285515447787826184538371043679686742911906030499155006593363828204042091771556770956681258224920746761599187502793197103774904498955924804274090882961618497826972177083202012142722169597406387454082 (-87566274395274319/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3043075678516947924351626630007413422306171847314666195943635659395984261918095789628306994767186407523570886356047872063255488636293551271199144068309791729136241214128562180739011797688291078683999455233317859952235969666525532643659476585599106 (-876228678016045703/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083146981016682803165529761101740735818488288506516020964029478767321335239207767468425459524088956645079065737901364784622391929945706954082769181929269016841458054169741046274489953982029646199750684930977486780893029945627189538556406595432578 (-11097086113197807/3125000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3043457656765612607978715197335777534936802134877147341115651911741760121785622923884834802515698799686183133724793424724503547111143037639603143091230820807669927730945510231857766646932802483921412862627228942471096477696942088204758377181089922 (-876338673213945053/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087022608124205838050858743417778662594658030422738511822278214978969772725087371793173343769570094771871049056723012007807221882722615067220119391506461549582159919114303198855656167748797557653070321380933853171336954566154709551720766326726785 (-177776570290402693/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088761397075304703304351296090184170274016036007176529330231845293006811656543020077259029997117389984734022404584611500234205840926556680573175566606985489138923707907343280531281733928465601084495032422414417660696045659271299753568539516915842 (-222345873725610249/62500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082897555601802749540945368773508648689549081868883509345160534782414990219068329470405352900959984752229576917613768685255210650466660204818784475466117828333233165128860486756125408108002579657705315143838121409506933174431226285477900034375944 (-7101560528034859/2000000000000000:ℚ) true)))

private theorem p481_cap_checked : ∀ j,ClippedCapPowers.Valid (p481_model.capPower j) (p481_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p481_support_checked : ∀ j,((p481_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 23,((p481_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p481_packedTree0 : ScopedClippedTree 23 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088839459728646085627796837940605990197031433193177886904368187560763430036469518043269598568921763024753666951103106458443972086758452149681341129569243662854980810608507628260950868691390375251030915733812729988360166576917745663903485218779266 (-222351497573011147/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086452831500302452273190159147426261315022192156721272162628636535559823149886924635854026300689589445951934018368756554166355745362590481275118426374644287677970013896857212013876424278144519895443231353943672900501771345698661713388302095876226 (-222179697829438271/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085778606681571942451199956162084491393535606373160076839248030676174697948096926853096161262718394117370343327102731285357669049988721404033965528006071298943986208302006023259757299843994036339962128151121557960985805454180419898705398769946754 (-444262323668713311/125000000000000000:ℚ) true)))

private theorem p481_packedTree0OK : p481_packedTree0.check p481_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p481_packedTree1 : ScopedClippedTree 23 9 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3041110255215925738450093814168266480354880993686285515447787826184538371043679686742911906030499155006593363828204042091771556770956681258224920746761599187502793197103774904498955924804274090882961618497826972177083202012142722169597406387454082 (-87566274395274319/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3043075678516947924351626630007413422306171847314666195943635659395984261918095789628306994767186407523570886356047872063255488636293551271199144068309791729136241214128562180739011797688291078683999455233317859952235969666525532643659476585599106 (-876228678016045703/250000000000000000:ℚ) true))

private theorem p481_packedTree1OK : p481_packedTree1.check p481_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p481_packedTree2 : ScopedClippedTree 23 9 :=
  .split 0 true p481_packedTree0 p481_packedTree1

private theorem p481_packedTree2OK : p481_packedTree2.check p481_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree0OK,p481_packedTree1OK⟩

private def p481_packedTree3 : ScopedClippedTree 23 9 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083146981016682803165529761101740735818488288506516020964029478767321335239207767468425459524088956645079065737901364784622391929945706954082769181929269016841458054169741046274489953982029646199750684930977486780893029945627189538556406595432578 (-11097086113197807/3125000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3043457656765612607978715197335777534936802134877147341115651911741760121785622923884834802515698799686183133724793424724503547111143037639603143091230820807669927730945510231857766646932802483921412862627228942471096477696942088204758377181089922 (-876338673213945053/250000000000000000:ℚ) true))

private theorem p481_packedTree3OK : p481_packedTree3.check p481_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p481_packedTree4 : ScopedClippedTree 23 9 :=
  .split 2 true p481_packedTree2 p481_packedTree3

private theorem p481_packedTree4OK : p481_packedTree4.check p481_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree2OK,p481_packedTree3OK⟩

private def p481_packedTree5 : ScopedClippedTree 23 9 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087022608124205838050858743417778662594658030422738511822278214978969772725087371793173343769570094771871049056723012007807221882722615067220119391506461549582159919114303198855656167748797557653070321380933853171336954566154709551720766326726785 (-177776570290402693/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088761397075304703304351296090184170274016036007176529330231845293006811656543020077259029997117389984734022404584611500234205840926556680573175566606985489138923707907343280531281733928465601084495032422414417660696045659271299753568539516915842 (-222345873725610249/62500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082897555601802749540945368773508648689549081868883509345160534782414990219068329470405352900959984752229576917613768685255210650466660204818784475466117828333233165128860486756125408108002579657705315143838121409506933174431226285477900034375944 (-7101560528034859/2000000000000000:ℚ) true))

private theorem p481_packedTree5OK : p481_packedTree5.check p481_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p481_packedTree6 : ScopedClippedTree 23 9 :=
  .split 1 true p481_packedTree4 p481_packedTree5

private theorem p481_packedTree6OK : p481_packedTree6.check p481_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree4OK,p481_packedTree5OK⟩

private theorem p481_tree_checked : p481_tree.check p481_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p481_tree=p481_packedTree6 from rfl]
  exact p481_packedTree6OK

private theorem p481_numeric300PositiveNoncyclic3d1To301d100Off12MinTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p481_model.core.parameters p X p481_model.core.orders p481_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p481_model.core.signs i (p481_model.core.orders i 0))
    (bank : p481_tree.BanksSound p481_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p481_model.core.orders p481_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p481_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p481_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p481_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p481_cap_checked,fun j => Fin.elim0 j⟩ ranges p481_tree bank p481_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off12MinTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p481_model.core.parameters.k:ℝ) (p481_model.core.parameters.A:ℝ)
      (p481_model.core.parameters.d:ℝ) (pairOrbitRow P) p481_model.core.orders p481_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p481_model.core.orders p481_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p481_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p481_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p481_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p481_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p481_model.core.parameters.firstTail:ℝ)+(p481_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p481_model.core.signs i (p481_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p481_numeric300PositiveNoncyclic3d1To301d100Off12MinTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off12MinCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off12MinTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p483_supportWords : Array ℕ := #[858340879436443600858493177917165078019807991274645495398029120900517768920947928924795766015523728368216259875437479758083816424928471572260256670666755154079926535626332356738401921204115377374666434420904309276510238125273594945847311935500816044192474189427883468390217519375542848079965162045489185159001376996905263729656406356629592988338034267360495728807391242965984652981189038428883650815165742673672280,
  9933588082596008667804247128292052813524520971099834523094709900112242125267778449699384087205157801891901230289074083372261294727654837593721676458387937655981748308305944870436949]

private def p483_model : ClippedChartReplay 64 23 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p483_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p483_tree : ScopedClippedTree 23 8 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087751713827351325030751477370640187489835444958270334367885847737834887666033479560752858203958333953883235522234324513293080883763048430743812484078623761829339965399079070620809680314099269398057750552731029414280158743055836919092610385408131 (-444546380968814991/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086978172059274466213306414769917112435064262918163238585971690514322085569199979513777159559414311649109036880486899321356004360124197306948839264670269283676693536042930665753103579182745050969019440698671821496710866495837449159207762508787843 (-222217510193528051/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086978172059274466213306414769917112435064262918163238585971690514322085569199979513777159559414311649109036880486899321356004360124197306948839264670269284450795519131296896487976754706310078736113517836452665695177305608535888927277219323252864 (-444435017632683333/125000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090183064636871035054469265221149783422420579672936245580890898498231202254392017622206901493800355444159648523561578679125104757681110403182558708224667377282628217941728519557761405938050264170395693456026773487048181471945549180395989035254020 (-889792860422499789/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089714688716823987178599250491032837733560917483283812779978556925824184826465437633704484265240557116238675539581644050854180512585412227836303772667697065288439864273386529080870691119396969927412980377086759559700417005303133842244842298409220 (-55603624875815631/15625000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079522316092990890160916880025940373681481721077642046953130242104468592213725129599955377089381748823849557857139581326956556970968784258760365653441269906856534571708834696251782531058085493612355413471821221546387796265719357982100959767404675 (-886723177049876979/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083620957026976126440197508239812513415712417872939537721131677930765199411585131850652442854033020341776534595659802155967549623697524940595735573194456154011824548277364681887073037701353020816491737322418280096675541245716472093147021049725188 (-13873489850165613/3906250000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3049237679213938829250042434819287007303465669803867242371934135659856665227777374929590952610749877110488893101663468858543641891868755148143976536650664927009110020446389647522821998258258391110669034747518966260594693029429937304115124719984769 (-878002961228255753/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073884275467608335666549691017823068194527538336146023368440024479249231941900097548233134836961051941420597002555920482235977663765607037453665884673740220513103104381669115830558423287960073745845780235598616991198975979943694594607537256792326 (-177019954369751039/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3062233925859866931742858050865532324023851170844901368724803537334356044587884645519298369531034168052310741314481474957393061998437111545757579636354241289014958062108361101119252537662560490359716390552865458424311597692305678972793156262560007 (-440872563106965601/125000000000000000:ℚ) true)))

private theorem p483_cap_checked : ∀ j,ClippedCapPowers.Valid (p483_model.capPower j) (p483_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p483_support_checked : ∀ j,((p483_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 23,((p483_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p483_packedTree0 : ScopedClippedTree 23 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087751713827351325030751477370640187489835444958270334367885847737834887666033479560752858203958333953883235522234324513293080883763048430743812484078623761829339965399079070620809680314099269398057750552731029414280158743055836919092610385408131 (-444546380968814991/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086978172059274466213306414769917112435064262918163238585971690514322085569199979513777159559414311649109036880486899321356004360124197306948839264670269283676693536042930665753103579182745050969019440698671821496710866495837449159207762508787843 (-222217510193528051/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086978172059274466213306414769917112435064262918163238585971690514322085569199979513777159559414311649109036880486899321356004360124197306948839264670269284450795519131296896487976754706310078736113517836452665695177305608535888927277219323252864 (-444435017632683333/125000000000000000:ℚ) true)))

private theorem p483_packedTree0OK : p483_packedTree0.check p483_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p483_packedTree1 : ScopedClippedTree 23 8 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090183064636871035054469265221149783422420579672936245580890898498231202254392017622206901493800355444159648523561578679125104757681110403182558708224667377282628217941728519557761405938050264170395693456026773487048181471945549180395989035254020 (-889792860422499789/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089714688716823987178599250491032837733560917483283812779978556925824184826465437633704484265240557116238675539581644050854180512585412227836303772667697065288439864273386529080870691119396969927412980377086759559700417005303133842244842298409220 (-55603624875815631/15625000000000000:ℚ) true))

private theorem p483_packedTree1OK : p483_packedTree1.check p483_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p483_packedTree2 : ScopedClippedTree 23 8 :=
  .split 0 true p483_packedTree0 p483_packedTree1

private theorem p483_packedTree2OK : p483_packedTree2.check p483_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree0OK,p483_packedTree1OK⟩

private def p483_packedTree3 : ScopedClippedTree 23 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079522316092990890160916880025940373681481721077642046953130242104468592213725129599955377089381748823849557857139581326956556970968784258760365653441269906856534571708834696251782531058085493612355413471821221546387796265719357982100959767404675 (-886723177049876979/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083620957026976126440197508239812513415712417872939537721131677930765199411585131850652442854033020341776534595659802155967549623697524940595735573194456154011824548277364681887073037701353020816491737322418280096675541245716472093147021049725188 (-13873489850165613/3906250000000000:ℚ) true))

private theorem p483_packedTree3OK : p483_packedTree3.check p483_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p483_packedTree4 : ScopedClippedTree 23 8 :=
  .split 2 true p483_packedTree2 p483_packedTree3

private theorem p483_packedTree4OK : p483_packedTree4.check p483_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree2OK,p483_packedTree3OK⟩

private def p483_packedTree5 : ScopedClippedTree 23 8 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3049237679213938829250042434819287007303465669803867242371934135659856665227777374929590952610749877110488893101663468858543641891868755148143976536650664927009110020446389647522821998258258391110669034747518966260594693029429937304115124719984769 (-878002961228255753/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073884275467608335666549691017823068194527538336146023368440024479249231941900097548233134836961051941420597002555920482235977663765607037453665884673740220513103104381669115830558423287960073745845780235598616991198975979943694594607537256792326 (-177019954369751039/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3062233925859866931742858050865532324023851170844901368724803537334356044587884645519298369531034168052310741314481474957393061998437111545757579636354241289014958062108361101119252537662560490359716390552865458424311597692305678972793156262560007 (-440872563106965601/125000000000000000:ℚ) true))

private theorem p483_packedTree5OK : p483_packedTree5.check p483_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p483_packedTree6 : ScopedClippedTree 23 8 :=
  .split 1 true p483_packedTree4 p483_packedTree5

private theorem p483_packedTree6OK : p483_packedTree6.check p483_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree4OK,p483_packedTree5OK⟩

private theorem p483_tree_checked : p483_tree.check p483_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p483_tree=p483_packedTree6 from rfl]
  exact p483_packedTree6OK

private theorem p483_numeric300PositiveNoncyclic3d1To301d100Off12MaxTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p483_model.core.parameters p X p483_model.core.orders p483_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p483_model.core.signs i (p483_model.core.orders i 0))
    (bank : p483_tree.BanksSound p483_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p483_model.core.orders p483_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p483_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p483_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p483_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p483_cap_checked,fun j => Fin.elim0 j⟩ ranges p483_tree bank p483_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off12MaxTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p483_model.core.parameters.k:ℝ) (p483_model.core.parameters.A:ℝ)
      (p483_model.core.parameters.d:ℝ) (pairOrbitRow P) p483_model.core.orders p483_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p483_model.core.orders p483_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p483_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p483_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p483_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p483_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p483_model.core.parameters.firstTail:ℝ)+(p483_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p483_model.core.signs i (p483_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p483_numeric300PositiveNoncyclic3d1To301d100Off12MaxTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off12MaxCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off12MaxTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (confined : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) :
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
  have boff10_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off10MinCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff10_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off10MaxCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag1_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Diag1MinCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag1_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Diag1MaxCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff12_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off12MinCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff12_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off12MaxCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  exact ⟨boff10_min, boff10_max, bdiag1_min, bdiag1_max, boff12_min, boff12_max⟩

#print axioms solution
